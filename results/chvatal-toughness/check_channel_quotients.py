"""Brute cut certificates and physical matching-port checks for clique channels."""
from itertools import combinations
from random import Random

def match(A,B,E):
    R={}
    def aug(a,V):
        for b in B:
            if (a,b) not in E or b in V:continue
            V.add(b)
            if b not in R or aug(R[b],V):
                R[b]=a
                return True
        return False
    for a in A:aug(a,set())
    return [(a,b) for b,a in R.items()]

def minimum_cover(A,B,E):
    for k in range(len(A)+len(B)+1):
        for X in combinations(A+B,k):
            if all(a in X or b in X for a,b in E):return X
    raise AssertionError()

def main():
    rng=Random(7397)
    checks=cuts=0
    for _ in range(420):
        d=rng.randint(2,5)
        points=[[(i,j) for j in range(rng.randint(4,8))] for i in range(d)]
        private=[T.pop() for T in points]
        channels={}
        for i,j in combinations(range(d),2):
            A=[v for v in points[i] if rng.random()<.45]
            B=[v for v in points[j] if rng.random()<.45]
            for a in A:points[i].remove(a)
            for b in B:points[j].remove(b)
            E={(a,b) for a in A for b in B if rng.random()<.6}
            channels[i,j]=E,match(A,B,E),minimum_cover(A,B,E)
            assert len(channels[i,j][1])==len(channels[i,j][2])
            checks+=1
        used=[v for _,M,_ in channels.values() for e in M for v in e]
        assert len(used)==len(set(used))
        for _ in range(13):
            p=[rng.randrange(d) for _ in range(d)]
            X={v for (i,j),(E,M,C) in channels.items() if p[i]!=p[j] for v in C}
            cost=sum(len(M) for (i,j),(E,M,C) in channels.items() if p[i]!=p[j])
            assert cost==len(X) and not (X & set(private))
            assert all(a in X or b in X for (i,j),(E,M,C) in channels.items() if p[i]!=p[j] for a,b in E)
            cuts+=1
    print(f"Checked {checks} literal bipartite matching/cover equalities and {cuts} disjoint channel cuts.")

if __name__=="__main__":
    main()
