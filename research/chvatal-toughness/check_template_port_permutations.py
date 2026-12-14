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
    print(f'{choices} exact pool-mean comparisons, {literal} literal derandomized lifts, {repairs} repaired failed placements, {formulas} reversible-pair formulas')

if __name__=='__main__':
    main()
