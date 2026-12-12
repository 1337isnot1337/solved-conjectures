from g4 import bits,fmt,admissible
from itertools import combinations
from collections import Counter
from functools import reduce
def mins(E):
    U=list(bits(reduce(int.__or__, E)))
    for k in range(1,len(U)+1):
        T=[sum(t) for t in combinations(U,k) if all(sum(t)&e for e in E)]
        if T:return k,T
def degree(E):
    return Counter(x for e in E for x in bits(e))

def eligible(E):
    k,T=mins(E)
    if k!=4:return False
    M=degree(E)
    U=[v for v,d in M.items() if d<3 and not any(t&v for t in T)]
    return len(U)>=4 or len(U)==3 and min(M[x] for x in U)==1

def check():
    for extra in ("367 468 479 589","367 468 569 789"):
        B=tuple(sum(1<<int(x) for x in e) for e in ('012 134 235 '+extra).split())
        M=degree(B)
        pairs=[i+j for i,j in combinations(M,2) if max(M[i],M[j])<3 and not any((i|j)&e==i|j for e in B)]
        for r in (2,3):
            n=u=v=0
            for P in combinations(pairs,r):
                if reduce(int.__or__,P).bit_count()!=2*r:continue
                H=B+tuple(p+1024 for p in P)
                if not admissible(H):continue
                n+=1
                if r==2:
                    if eligible(H):
                        print("two",fmt(H))
                        v+=1
                    continue
                if min(degree(H).values())<2 or mins(H)[0]!=5:continue
                u+=1
                for e in H:
                    R=tuple(f for f in H if e!=f)
                    if eligible(R):
                        print("three",fmt(H),fmt([e]))
                        v+=1
            print(extra,r,n,u,v)
if __name__=='__main__':check()
