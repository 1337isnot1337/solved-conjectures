"""Verify cactus Euler segments, repair marks, and splice bridge paths."""
from collections import Counter, defaultdict
from random import Random

from verify_alternating_spokes import edges_of
from verify_cycle_chains import glue
from verify_pseudoforests import forest_paths, verify


def local(cycles, types, degrees):
    d = Counter(x for c in cycles for x in c)
    candidates = [[x for x in c if d[x]==1] for c in cycles
                  if sum(d[x]>1 for x in c)==1]
    marks = [min(c,key=lambda x:(not degrees[x]%2,types[x]=="U"))
             for c in candidates]
    assert len(marks) >= 2
    repair = False
    if (all(types[x]!="U" and degrees[x]%2==0 for x in marks)
            and sum(types[x]=="E" for x in marks)%2
            and not any(types[x]=="U" and degrees[x]%2==0 for x in d)):
        j = next(i for i,x in enumerate(marks) if types[x]=="E")
        alternatives = [x for x in candidates[j] if types[x]=="O"]
        if alternatives:
            marks[j]=alternatives[0]
        else:
            marks.append(next(x for x in candidates[j] if x!=marks[j]))
        repair = True
    out=defaultdict(list)
    for c in cycles:
        for x,y in zip(c,c[1:]+c[:1]):
            out[x].append(y)
    stack=[marks[0]]
    rev=[]
    while stack:
        v=stack[-1]
        if out[v]:
            stack.append(out[v].pop())
        else:
            rev.append(stack.pop())
    circuit=rev[::-1]
    assert circuit[0]==circuit[-1]==marks[0]
    assert len(circuit)==1+sum(map(len,cycles))
    steps=[i for i,x in enumerate(circuit) if x in marks]
    assert len(steps)==len(marks)+1
    paths=[circuit[a:b+1] for a,b in zip(steps,steps[1:])]
    return paths,repair


def run(cacti, forest, types):
    fs,deg=forest_paths(len(types),forest)
    paths=[]
    repairs=branching=0
    edges=[frozenset(e) for e in forest]
    for cycles in cacti:
        ends=Counter(x for c in cycles for x in c)
        branching+=any(sum(ends[x]>1 for x in c)>=3 for c in cycles)
        p,r=local(cycles,types,deg)
        repairs+=r
        paths.extend(p)
        edges.extend(e for c in cycles for e in edges_of(c+[c[0]]))
    assert len(set(edges))==len(edges)
    result,splices=glue(fs,paths,deg)
    verify(types,edges,result)
    return len(result),splices,repairs,branching


def main():
    rng=Random(583)
    counts=[0]*4
    for test in range(7000):
        n=0
        cacti=[]
        cells=[]
        for _ in range(rng.randint(1,6)):
            first=n
            if rng.random()<0.20:
                n+=1
                cells.append([first])
                continue
            group=[]
            for k in range(rng.randint(2,12)):
                size=rng.randint(3,8)
                c=list(range(n,n+size-(k>0)))
                n+=len(c)
                if k:
                    c.append(rng.randrange(first,c[0]))
                rng.shuffle(c)
                group.append(c)
            cacti.append(group)
            cells.append(list(range(first,n)))
        forest=[(rng.choice(cells[rng.randrange(i)]),rng.choice(cells[i]))
                for i in range(1,len(cells))]
        types=[rng.choice("UOE" if test%3 else "OE") for _ in range(n)]
        types[rng.randrange(n)]="O"
        counts=[a+b for a,b in zip(counts,run(cacti,forest,types))]
    # Three different joints on the central cycle; exactly one E-only leaf.
    cs=[[0,1,2],[0,3,4],[1,5,6],[2,7,8]]
    assert run([cs],[],list("OOOEEOOOO"))==(4,0,1,1)
    assert all(counts)
    print("7,000 fixtures: paths, splices, parity repairs, branching blocks:", counts)


if __name__=="__main__":
    main()
