"""Physical replay of rooted block excursions and unicyclic cores."""
from itertools import permutations
from random import Random


def assemble(blocks, k, rng, core=()):
    """blocks are (parent, children, kind), created in rooted order."""
    q=1+max([0,*core,*(v for _,L,_ in blocks for v in L)])
    ports=[set(range(i*(k+2),(i+1)*(k+2))) for i in range(q)]
    boundary=[P.copy() for P in ports]
    children=[[] for _ in range(q)]
    arcs=set(); weak={}; folded=0;
    if core:
        for a,b in zip(core,core[1:]+core[:1]):
            arcs.add((a,b))
            if rng.random()<.46: arcs.add((b,a))
    for x,L,kind in blocks:
        cyc=(x,*L)
        children[x].append((L,kind))
        if kind=='clique':
            arcs.update((a,b) for a in cyc for b in cyc if a!=b)
        else:
            if kind=='mixed':
                arcs.add((L[0],x))
                weak[L[-1],x]=k-1
                for a,b in zip(L,L[1:]):
                    arcs.add((b,a));weak[b,a]=1
            for a,b in zip(cyc,cyc[1:]+cyc[:1]):
                arcs.add((a,b))
                if kind in ('ring','bridge'): arcs.add((b,a))
    for a,b in sorted(arcs):
        boundary[a].update(rng.sample(sorted(ports[b]),weak.get((a,b),k)))
    paths=[]
    for i,P in enumerate(ports):
        n=rng.randint(1,len(P))
        W=[[('h',i,j,z) for z in range(1+rng.randrange(3))] for j in range(n)]
        W += [[] for _ in range(len(P)-n)]
        rng.shuffle(W)
        paths.append(W)
    def choices(items,free):
        matched={}
        def augment(j,seen):
            for s in sorted(items[j]&free):
                for cap in range(2):
                    key=(s,cap)
                    if key in seen: continue
                    seen.add(key)
                    if key not in matched or augment(matched[key],seen):
                        matched[key]=j;return True
            return False
        for j in range(len(items)):
            assert augment(j,set())
        return {j:s for (s,_),j in matched.items()}
    def options(L,kind):
        if kind=='bridge' or kind=='directed': return {L[-1]:L}
        if kind=='ring': return {L[-1]:L,L[0]:L[::-1]}
        return {v:tuple(w for w in L if w!=v)+(v,) for v in L}
    def weave(x, incoming, extra=None):
        nonlocal folded
        free=ports[x]-{incoming}
        opts=[({L[0]:L,L[-1]:L} if kind=='mixed' else options(L,kind))
              for L,kind in children[x]]
        lists=[set().union(*(boundary[i]&free for i in O)) for O in opts]
        if extra is not None: lists.append({extra[0]})
        sol=choices(lists,free)
        bins={s:[] for s in free}
        if extra is not None: bins[sol[len(opts)]].append(extra[1])
        for j,O in enumerate(opts):
            slot=sol[j]
            final=next(i for i in O if slot in boundary[i])
            order=O[final]
            kind=children[x][j][1]
            if kind=='mixed' and final==order[0]:
                folded+=1
                arrivals=[];back=[]
                for pos,(prev,v) in enumerate(zip((x,*order),order)):
                    A=boundary[prev]&ports[v]
                    if pos+1==len(order):
                        arrivals.append(min(A));break
                    Z=boundary[order[pos+1]]&ports[v]
                    a,z=next((a,z) for a in sorted(A) for z in sorted(Z) if a!=z)
                    arrivals.append(a);back.append(z)
                seq=[arrivals[-1],*weave(order[-1],arrivals[-1])]
                for pos in range(len(order)-2,-1,-1):
                    seq=[arrivals[pos],*weave(order[pos],arrivals[pos],(back[pos],seq))]
            else:
                seq=[]
                for prev,v in zip((x,*order),order):
                    w=min(boundary[prev]&ports[v])
                    seq += [w,*weave(v,w)]
            bins[slot].append(seq)
        walk=[]
        for path,s in zip(paths[x],sorted(free)):
            walk+=path
            box=bins[s]
            if not box: walk.append(s)
            elif len(box)==1: walk += [*box[0],s]
            else:
                assert len(box)==2
                walk += [*box[0],s,*box[1][::-1]]
        if incoming is not None: walk+=paths[x][-1]
        return walk
    if core:
        cyc=[]
        for x,y in zip(core[-1:]+core[:-1],core):
            s=min(boundary[x]&ports[y])
            cyc += [s,*weave(y,s)]
    else:
        cyc=weave(0,None)
    S=set().union(*ports)
    universe=S|{v for A in paths for W in A for v in W}
    legal={frozenset((a,b)) for A in paths for W in A for a,b in zip(W,W[1:])}
    legal.update(frozenset((s,v)) for i,A in enumerate(paths) for W in A
                 for v in W for s in boundary[i])
    assert len(cyc)==len(set(cyc))==len(universe) and set(cyc)==universe
    assert all((a in S and b in S) or frozenset((a,b)) in legal
               for a,b in zip(cyc,cyc[1:]+cyc[:1]))


    return folded


def negative(k):
    P=[set(range(i*k,(i+1)*k)) for i in range(3)]
    B=[P[0]|P[1],P[0]|P[1]|P[2],{min(P[0])}|P[1]|P[2]]
    for m in range(1,7):
        a=set().union(*(B[i] for i in range(3) if m>>i&1))
        b=set().union(*(P[i] for i in range(3) if m>>i&1))
        assert len(a-b)>=k
    legal_return=set()
    for L in permutations([1,2]):
        if all(B[a]&P[b] for a,b in zip((0,*L),(*L,0))):
            legal_return |= B[L[-1]]&P[0]
    assert legal_return == {min(P[0])}


def main():
    rng=Random(2317)
    balanced=unicycle=non=folded=0
    for k in range(2,8):
        negative(k);non+=1
        for trial in range(85):
            modes=('bridge','ring','clique','directed','mixed')
            q=1;blocks=[];cnt=[0]
            for b in range(1+trial%16):
                x=rng.choice([i for i in range(q) if cnt[i]<(2*k if i==0 else 2*k-3)])
                kind=rng.choice(modes)
                sz=1 if kind=='bridge' else rng.randint(2,5)
                blocks.append((x,tuple(range(q,q+sz)),kind))
                q+=sz;cnt[x]+=1;cnt.extend([0]*sz)
            folded+=assemble(blocks,k,rng);balanced+=1
            q=3+trial%14;core=tuple(range(q));blocks=[];cnt=[0]*q
            for b in range(trial%24):
                x=rng.choice([i for i in range(q) if cnt[i]<2*k-2])
                blocks.append((x,(q,),'bridge'));cnt[x]+=1;q+=1;cnt.append(0)
            assemble(blocks,k,rng,core);unicycle+=1
    assert folded>0
    print(f'{balanced} block-cut literal Hamilton cycles using {folded} folded blocks; {unicycle} asymmetric ring-core assemblies; {non} strict legal-return obstructions')

if __name__=='__main__':
    main()
