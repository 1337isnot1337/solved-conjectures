"""Exact checks of port permutation moments and literal endpoint lifting."""
from collections import defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import factorial, prod
from random import Random


class Template:
    def __init__(self,labels,paths, pools=None):
        self.labels=labels
        self.n=len(labels)
        self.paths=paths
        groups=defaultdict(list)
        for j,i in enumerate(labels):
            groups[frozenset((i,labels[j-1]))].append(j)
        self.pools=list(groups.values()) if pools is None else pools
        self.pool={v:i for i,G in enumerate(self.pools) for v in G}

    def bad(self,i,P,l,r):
        u,v=P
        return not ((l in u and r in v) or (l in v and r in u))

    def expected(self,assignment):
        left=[set(G)-set(assignment.values()) for G in self.pools]
        counts={i:Fraction(0) for i in self.paths}
        def opts(x):
            return [assignment[x]] if x in assignment else left[self.pool[x]]
        for l,i in enumerate(self.labels):
            r=(l+1)%self.n
            pairs=[(a,b) for a in opts(l) for b in opts(r) if a!=b]
            assert pairs
            counts[i]+=Fraction(sum(self.bad(i,P,a,b) for P in self.paths[i]
                                    for a,b in pairs),len(pairs))
        return counts

    def potential(self,assignment):
        F=self.expected(assignment)
        return sum(F[i]/self.labels.count(i) for i in self.paths)

    def fix(self):
        A={}
        old=self.potential(A);assert old<1
        for v in range(self.n):
            opts=[s for s in self.pools[self.pool[v]] if s not in A.values()]
            z,s=min((self.potential(A|{v:s}),s) for s in opts)
            assert z<=old
            A[v]=s;old=z
        assert self.potential(A)<1
        return A

    def lift(self,A):
        own=defaultdict(dict)
        for i,P in self.paths.items():
            matches=own[i]
            visits=[v for v,x in enumerate(self.labels) if x==i]
            def augment(h,seen):
                for v in visits:
                    if v in seen or self.bad(i,P[h],A[v],A[(v+1)%self.n]):continue
                    seen.add(v)
                    if v not in matches or augment(matches[v],seen):
                        matches[v]=h;return True
                return False
            if not all(augment(h,set()) for h in range(len(P))):return False
        route=[]
        for v,i in enumerate(self.labels):
            s,z=A[v],A[(v+1)%self.n]
            route.append(s)
            h=own[i].get(v)
            if h is not None:
                a,b=self.paths[i][h]
                if s in a and z in b:route += [(i,h,0),(i,h,1)]
                else:
                    assert s in b and z in a
                    route += [(i,h,1),(i,h,0)]
        assert len(route)==len(set(route))==self.n+2*sum(map(len,self.paths.values()))
        def legal(a,b):
            if isinstance(a,int) and isinstance(b,int):return a!=b
            if isinstance(b,int):a,b=b,a
            if isinstance(a,int):return a in self.paths[b[0]][b[1]][b[2]]
            return a[:2]==b[:2] and a[2]!=b[2]
        assert all(legal(a,b) for a,b in zip(route,route[1:]+route[:1]))
        return True



def joint_rare(r,rng):
    labels=[0,1,2]*r+[1,0,2]
    n=len(labels)
    visits={i:[v for v in range(n) if labels[v]==i] for i in range(3)}
    T=Template(labels,{i:[] for i in visits})
    v0=next(v for v in visits[0] if labels[v-1]==1)
    v1=next(v for v in visits[1] if labels[v-1]==2)
    pool0=T.pools[T.pool[v0]];pool1=T.pools[T.pool[v1]]
    assert len(pool0)==len(pool1)==r+1
    # Force identity to be a bad arrangement for both frozen one-sided problems.
    special_slot=v0;special_token=v1
    bad=[(v0,h,v0,special_slot) for h in visits[0]]
    bad += [(v1,special_token,v1,s) for s in pool1]
    probs=[Fraction(1,len(visits[labels[v]])*len(T.pools[T.pool[j]]))
           for v,h,j,s in bad]
    for e,(v,h,j,s) in enumerate(bad):
        load=sum(p for k,((v2,h2,j2,s2),p) in enumerate(zip(bad,probs)) if k!=e
                 and ((labels[v2]==labels[v] and (v2==v or h2==h))
                      or (T.pool[j2]==T.pool[j] and (j2==j or s2==s))))
        assert load<=Fraction(1,4) and probs[e]<Fraction(1,2)
    assert all(any(v==v0 and h==t and s==special_slot for v,h,j,s in bad)
               for t in visits[0])
    assert all(any(v==v1 and h==special_token and s==t for v,h,j,s in bad)
               for t in pool1)
    A={};P={}
    for group in T.pools:
        C=group[:];rng.shuffle(C);A.update(zip(group,C))
    for group in visits.values():
        C=group[:];rng.shuffle(C);P.update(zip(group,C))
    rounds=0
    while True:
        flaws=[(v,h,j,s) for v,h,j,s in bad if P[v]==h and A[j]==s]
        if not flaws:break
        v,h,j,s=flaws[0]
        w=rng.choice(visits[labels[v]])
        z=rng.choice(T.pools[T.pool[j]])
        P[v],P[w]=P[w],P[v];A[j],A[z]=A[z],A[j]
        rounds+=1;assert rounds<1000
    sequence=[]
    for v in range(n):sequence += [A[v],(P[v],0),(P[v],1)]
    assert len(sequence)==len(set(sequence))==3*n
    triples={(v,h,j,s) for v,h,j,s in bad}
    assert all((v,P[v],v,A[v]) not in triples and
               (v,P[v],(v+1)%n,A[(v+1)%n]) not in triples for v in range(n))
    return rounds



def options_replay(rng):
    # Each visit has a distinct labeled token. All tokens have an anchored
    # bad/good rotation, realized inside its own four-vertex clique.
    labels=[0,1,2]*10
    n=len(labels)
    V={i:[j for j in range(n) if labels[j]==i] for i in range(3)}
    T=Template(labels,{i:[] for i in V})
    A={};P={};Y={j:0 for j in range(n)} # all bad initially
    for G in T.pools:
        U=G[:];rng.shuffle(U);A.update(zip(G,U))
    for G in V.values():
        U=G[:];rng.shuffle(U);P.update(zip(G,U))
    # Each of four indices carries at most 1/64: only the left incidence
    # can be bad, and every (token, visit) sees the same option weight.
    prob=Fraction(1,64)
    for G in V.values():
        for v in G:
            q=len(T.pools[T.pool[v]])
            assert sum((prob/(len(G)*q) for h in G for s in T.pools[T.pool[v]]),Fraction())==prob
    assert 4*prob<Fraction(1,4)
    times=0
    while True:
        v=next((j for j in range(n) if Y[P[j]]==0),None)
        if v is None:break
        h=P[v];w=rng.choice(V[labels[v]])
        u=rng.choice(T.pools[T.pool[v]])
        P[v],P[w]=P[w],P[v];A[v],A[u]=A[u],A[v]
        Y[h]=int(rng.randrange(64)!=0)
        times+=1;assert times<1000
    seq=[]
    for v in range(n):
        h=P[v]
        # Starting from exit 3, (3,2,1,0) rotates at 2 to (3,2,0,1).
        actual=[(h,j) for j in (1,0,2,3)]
        assert Y[h]==1
        seq += [A[v],*actual]
    assert len(seq)==len(set(seq))==5*n
    def legal(a,b):
        if isinstance(a,int) and isinstance(b,int):return a!=b
        if isinstance(a,int):return b[1]!=0
        if isinstance(b,int):return a[1]!=0
        return a[0]==b[0] and a[1]!=b[1]
    assert all(legal(a,b) for a,b in zip(seq,seq[1:]+seq[:1]))
    return times


def main():
    rng=Random(390)
    choices=literal=formulas=repairs=0
    for run in range(550):
        q=rng.randrange(2,5)
        labels=list(range(q))+[rng.randrange(q) for _ in range(rng.randrange(1,6))]
        rng.shuffle(labels);n=len(labels)
        paths={i:[tuple({j for j in range(n) if rng.random()<.92} for _ in range(2))
                  for _ in range(rng.randint(1,labels.count(i)))] for i in range(q)}
        T=Template(labels,paths)
        actual=T.expected({})
        if prod(factorial(len(P)) for P in T.pools)<=180:
            exact={i:Fraction(0) for i in paths};count=0
            for perms in product(*(list(permutations(P)) for P in T.pools)):
                A={v:s for P,C in zip(T.pools,perms) for v,s in zip(P,C)}
                for i,F in T.expected(A).items():exact[i]+=F
                count+=1
            assert actual=={i:x/count for i,x in exact.items()}
            choices+=1
        if T.potential({})<1:
            assert T.lift(T.fix());literal+=1
    for m in range(4,15):
        n=m+2; labels=[0]*m+[1]*2;universe=set(range(n));d=m//2
        U={1,2} if d>2 else {1}
        V=set(range(d+1,m))
        paths={0:[(U,V)]+[(universe,universe)]*(m-1),1:[(universe,universe)]}
        T=Template(labels,paths)
        assert not T.lift(dict(enumerate(range(n))))
        assert T.lift(T.fix())
        repairs+=1
    for q in range(2,10):
        for P in product(range(4),repeat=4):
            if sum(P)!=q:continue
            d,x,y,u=P;typ=[0]*d+[1]*x+[2]*y+[3]*u
            bad=sum(not ((a&1 and b&2) or (a&2 and b&1))
                    for a,b in permutations(typ,2))
            assert bad==q*(q-1)-(q-d)*(q-d-1)+x*(x-1)+y*(y-1)
            formulas+=1
    nr=sum(options_replay(rng) for _ in range(30))
    print(f'30 whole-path rotation-family literal lifts; {nr} sampled option resamplings')
    swaps=sum(joint_rare(r,rng) for r in range(4,27) for _ in range(8))
    assert swaps>0
    print(f'184 joint-only placements certified and lifted; {swaps} sampled canonical resamplings')
    print(f'{choices} exact pool-mean comparisons, {literal} literal derandomized lifts, {repairs} repaired failed placements, {formulas} reversible-pair formulas')

if __name__=='__main__':
    main()
