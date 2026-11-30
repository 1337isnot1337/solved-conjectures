# What survives deletion in a fixed distance-order chamber

Partial research for [Erdős Problem 155](https://www.erdosproblems.com/155), [issue 1186](https://github.com/1337isnot1337/solved-conjectures/issues/1186). This studies a restriction on allowed moves, not the conjecture itself.

For an integer Sidon ruler, fix the order of all its labelled positive distances. The **chamber** is the set of real rulers with that order and with successive distances in the list, starting at zero, separated by at least 1. This is a linear program in the consecutive gaps of the marks. [Notik, §§2 and 7](https://arxiv.org/pdf/2611.22656v2) studies these chambers and credits [Ma and Zhang](https://doi.org/10.5281/zenodo.24446067) with showing that a cyclic perfect difference set cut at its largest gap is shortest in its own chamber. The [published mathematical summary](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Geometry/FiniteGeometry/NotikSingerChamber.html) describes the short-distance argument. These results concern the original marks, not varying the cardinality. Below is a deletion estimate based on the same rank idea.

## Short-distance rank after a deletion

In any chamber, an interval of rank $r$ has new length at least $r$, where the smallest positive distance has rank 1. Therefore, after deleting a mark $b$ of an integer ruler, if the new adjacent gaps have ranks $r_1,\ldots,r_k$ among all surviving positive distances, the minimum real chamber span $C_b$ is at least their sum. The positions of the marks may move in either direction. The claim is not restricted to gap-wise contractions, but says nothing when labelled distances are allowed to change order.

**Average bound for largest-gap cuts.** Let $m\ge3$ and take a cyclic perfect difference set with $m$ marks, in a cycle of size $v=m(m-1)+1$. Delete no marks yet: cut at its largest cyclic gap $G$, yielding a ruler $A$ of span $L=v-G$. For each choice of a single mark $b$ to delete, use the chamber of the resulting ruler (with the same linear cut). Then
```math
\frac1m\sum_{b\in A}(L-C_b)\le 3(m-1).
```

**Proof.** Write $H=G-1$ and let $g_1,\ldots,g_{m-1}$ be the linear gaps of $A$. The cyclic gaps are distinct because the directed differences modulo $v$ are distinct, so each $g_i\le H$. Every integer in $[1,H]$ occurs as an ordinary positive linear difference: a directed difference that wraps across the cut has value at least $G$.

For a mark $b$ and integer $t\le H$, let $N_b(t)$ count the original linear distances at most $t$ incident to $b$. Every unchanged gap $g$ after deleting $b$ has rank at least $g-N_b(g)$, because that many lengths at most $g$ survive. For an interior deletion, two consecutive gaps $a,c$ are replaced by a gap $a+c$. Its rank is at least $\min(a+c,H)-N_b(H)$, by counting the surviving lengths up to $\min(a+c,H)$. At an endpoint deletion there is no merged gap, and just the endpoint gap is lost. Thus $L-C_b$ is bounded by the sum of three terms:

- the sum of $N_b(g)$ over unchanged gaps;
- $N_b(H)$ for an interior deletion;
- the excess $\max(0,a+c-H)$ for an interior deletion, or the lost endpoint gap for an endpoint deletion.

The sum of the first term over all deletions is at most $2L$: for each original gap $g$, the sum of $N_b(g)$ over all marks is $2g$, since every length up to $g$ occurs once and has two incident marks. The second term sums to at most $2H$ for the same reason. For the third term, $a,c\le H$ implies $\max(0,a+c-H)\le(a+c)/2$. Summing over interior deletions gives at most $L-(g_1+g_{m-1})/2$; adding the endpoint losses brings this to at most $L+H$. These three contributions total at most $3L+3H=3(v-1)$, proving the claim.

For example, at most half the deletions can save strictly more than $6(m-1)$ in their chambers. The estimate is only an average and an upper bound on saving. It does not control the best deletion, does not show any saving tending to infinity, and does not say that largest-gap cuts are globally optimal.

## Exact obstruction even when another rearrangement works

Take $A=(0,1,8,11,13,17)$, an exact six-mark optimum. After deleting each mark in order, the exact real minima of the five-mark chambers are $16,16,12,13,13,12$. Hence no move staying in one of those chambers can attain the global five-mark optimum 11. Yet deleting 17 and translating the two-piece subset $(8,13)$ left by 4, while keeping $(0,1,11)$ unchanged, attains $(0,1,4,9,11)$. The two-piece move works here specifically because it crosses distance-order boundaries.

The code checks integer optimality exhaustively, then checks exact dual and primal chamber certificates without an optimization library. Each dual row is a pair of labelled distances (longer first, then shorter), with an integer weight. The weighted sum of the rows is the span expression. The listed primal gaps give equality. The script also checks the rank bounds after every deletion for two small cyclic perfect difference sets and all their unit multipliers.

```python
from itertools import combinations, permutations
from math import gcd

def distances(A):
    return {A[j]-A[i] for i,j in combinations(range(len(A)),2)}

def sid(A):
    return len(distances(A)) == len(A)*(len(A)-1)//2

def order(A):
    return sorted(combinations(range(len(A)),2),key=lambda t:A[t[1]]-A[t[0]])

def rm(A,b):
    return tuple(x for x in A if x!=b)

A=(0,1,8,11,13,17)
B=(0,1,4,9,11)
assert sid(A) and sid(B)
assert not any(sid((0,)+Q) for Q in combinations(range(1,17),5))
assert not any(sid((0,)+Q) for Q in combinations(range(1,11),4))

# Each entry: new gaps and (longer mark pair, shorter mark pair, weight).
R=[
 ((7,3,2,4),[(12,23,3),(34,12,7),(13,34,5),(1,24,1)]),
 ((7,3,2,4),[(12,23,3),(34,12,7),(13,34,5),(1,24,1)]),
 ((1,6,2,3),[(1,0,5),(34,23,2),(12,24,1),(13,2,4)]),
 ((1,5,4,3),[(1,0,4),(23,34,2),(12,23,4),(24,2,3)]),
 ((1,5,3,4),[(1,0,4),(34,23,2),(12,34,4),(24,2,3)]),
 ((1,6,3,2),[(1,0,5),(23,34,2),(12,24,1),(14,3,4)]),
]
mins=[]
for b,(g,rows) in zip(A,R):
    X=rm(A,b)
    Y=tuple(sum(g[:i]) for i in range(5))
    assert sid(Y) and all(t>0 for t in g) and order(Y)==order(X)
    coeff=[0]*4
    for longs,shorts,w in rows:
        i,j=divmod(longs,10)
        k,l=divmod(shorts,10)
        assert w>0 and X[j]-X[i]>X[l]-X[k]
        for t in range(4):
            coeff[t]+=w*(int(i<=t<j)-int(k<=t<l))
    assert coeff==[1]*4 and sum(w for _,_,w in rows)==Y[-1]
    mins.append(Y[-1])
assert mins==[16,16,12,13,13,12]

trials=0
for S in ((0,1,3,9),(0,1,3,8,12,18)):
    m=len(S)
    v=m*(m-1)+1
    for u in range(1,v):
        if gcd(u,v)!=1:
            continue
        T=sorted(u*x%v for x in S)
        assert {(y-x)%v for x,y in permutations(T,2)}==set(range(1,v))
        cyc=[(T[(i+1)%m]-T[i])%v for i in range(m)]
        cut=T[(cyc.index(max(cyc))+1)%m]
        X=tuple(sorted((x-cut)%v for x in T))
        L=X[-1]
        rank_losses=[]
        for b in X:
            Y=rm(X,b)
            D=sorted(distances(Y))
            r=sum(1+D.index(y-x) for x,y in zip(Y,Y[1:]))
            rank_losses.append(L-r)
            trials+=1
        assert sum(rank_losses)<=3*m*(m-1)
print(f"six primal-dual certificates; {trials} cyclic deletion rank checks")
```

## Eligibility and next step

Notik's real-vs-integer comparison, and the prior theorem on full largest-gap cuts, are not resolutions of Erdős 155. Neither controls the difference between consecutive unrestricted integer optima. No complete resolution surfaced in these sources; direct access to the original Ma–Zhang DOI was unavailable in this pass, and the covered registry sources from the previous checkpoints are not expanded by this note. A proof route relying on a single fixed chamber would need a genuinely new uniform lower bound on the *available* saving, or a way to cross chambers with controlled collisions. The finite obstruction excludes the stronger exact-next-optimum claim even with arbitrary real movements within the chamber.
