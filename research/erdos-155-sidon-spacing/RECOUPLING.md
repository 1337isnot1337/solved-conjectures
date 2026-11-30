# Two-piece recoupling and a barrier at exact optima

Partial research for [Erdős Problem 155](https://www.erdosproblems.com/155), tracked in [issue 1186](https://github.com/1337isnot1337/solved-conjectures/issues/1186). This is a move criterion and a limitation of that move, not a proof or disproof of the conjecture. See [the initial checkpoint](README.md) for the statement and [end blocks](END-BLOCKS.md) for the separate averaging route.

## Exact criterion for any partition, including interleaving

Let a Sidon ruler be partitioned into two nonempty pieces, possibly after one mark is deleted. Independently reflect either piece if desired and translate each to minimum zero, obtaining the sets $P,Q$. Reflection preserves the internal positive-difference sets, which are individually repetition-free and disjoint. Write $I$ for their union. Both parts can now be moved and even interleaved; up to overall translation the result is $P\cup(Q+t)$ for an integer $t$. Let $`Z=\{p-q:p\in P,q\in Q\}`$. Each element of $Z$ identifies its ordered pair uniquely: equality of two signed cross-differences would otherwise give a common positive internal difference.

Assuming both piece diameters are at most $H$, the translations giving a Sidon ruler of the intended cardinality and diameter at most $H$ are exactly the integers in the following interval not in the forbidden set below:
```math
[\max(P)-H,\ H-\max(Q)].
```
```math
Z\ \cup\ (Z+I)\ \cup\ (Z-I)\ \cup\ \left\{\frac{z+w}{2}: z,w\in Z,\ z\ne w,\ z+w\equiv0\pmod 2\right\}.
```

Indeed the endpoints of the translation interval force every distance between a point of $P$ and a point of $Q+t$ to be at most $H$. A cross-distance has signed value $t-z$. The first set forbids overlap of marks; the next two prevent equality of its magnitude with an internal difference. Two distinct cross-distances can agree only with opposite signs, and this happens just when $2t=z+w$. These exhaust the ways to fail. If the pieces do not interleave and one is wholly on one side of the other, all signs are the same and the last set is unnecessary.

Consequently, if $A$ is an $m$-mark ruler of exactly optimal length $L(m)$ and $d=L(m)-L(m-1)$, then **for every deletion and every two-piece partition of what survives**, both orientations of one piece must have their entire permissible translation interval covered at $H=L(m)-d-1$, unless a piece already exceeds $H$. Reflection of the other piece need not be treated separately: reflecting the whole resulting configuration exchanges the two simultaneous orientation choices without changing feasibility. This is an exact necessary condition, not an asymptotic argument.

## Arbitrary two-piece recoupling need not reach the next optimum

Let $A=(0,1,8,12,14,17)$. It is an optimal six-mark ruler. No deletion and repartition into two independently translated or reflected subsets of $A$ attains a five-mark ruler of length 11, even allowing arbitrary interleaving. This is not a counterexample to the conjecture: the actual increment at six marks is 6, and the obstruction concerns how an extremizer can be converted to a smaller one.

The exhaustive certificate below establishes that no normalized six-mark ruler fits in $[0,16]$, and that the only normalized five-mark rulers in $[0,11]$ up to reflection are $B=(0,1,4,9,11)$ and $C=(0,2,7,8,11)$. To see why the two-piece move cannot reach either one, the **shape** of a subset is its sorted list after translating its minimum to zero and taking the lexicographically smaller orientation. Neither $B$ nor $C$ has a four-mark shape in common with $A$, excluding the split 1+4. For a split 2+3, the common three-mark shapes and candidate complementary pair distances are:

| Target | Common triple shape | Complementary pair distance in target | Available pair distances outside that triple in A |
|---|---|---:|---|
| B | (0, 4, 9) | 10 | 1, 13, 14 |
| B | (0, 4, 11) | 8 | 3, 14, 17 |
| C | (0, 1, 8) | 9 | 2, 3, 5 |
| C | (0, 4, 11) | 6 | 3, 14, 17 |
| C | (0, 4, 9) | 8 | 1, 13, 14 |
| C | (0, 3, 9) | 7 | 1, 11, 12 |

No target distance is available. Three pieces do suffice for this particular example: keep the pair $(0,1)$, translate $(12,17)$ to $(4,9)$, translate the singleton 14 to 11, and delete 8. This gives $B$. A method requiring two-piece reachability of the exact next optimum for every extremizer is therefore false. A weaker bound sufficient for the conjecture may still hold, because it would only require some unbounded saving, not the entire increment. The present calculation supplies no such uniform saving.

## Reproducible check

The exhaustive finite checks below support only the finite obstruction and test the move criterion. The move criterion itself is proved above. Run with Python 3 and no dependencies.

```python
from itertools import combinations, product

def dif(X):
    return [b-a for a, b in combinations(X, 2)]

def sid(X):
    D = dif(X)
    return min(D, default=1) > 0 and len(D) == len(set(D))

def norm(X):
    return tuple(x-X[0] for x in X)

def flip(X):
    return tuple(X[-1]-x for x in reversed(X))

def shape(X):
    X = norm(X)
    return min(X, flip(X))

def rulers(m, H):
    return {(0,)+X for X in combinations(range(1, H+1), m-1)
            if sid((0,)+X)}

def forbidden(P, Q):
    Z = [p-q for p, q in product(P, Q)]
    assert len(Z) == len(set(Z))
    I = dif(P)+dif(Q)
    assert len(I) == len(set(I))
    return (set(Z)
            | {z+s*d for z, d, s in product(Z, I, (-1, 1))}
            | {(z+w)//2 for z, w in combinations(Z, 2) if (z+w)%2 == 0})

A = (0,1,8,12,14,17)
B, C = (0,1,4,9,11), (0,2,7,8,11)
assert sid(A) and not rulers(6, 16)
assert rulers(5, 11) == {B, C, flip(B), flip(C)}
assert not ({shape(X) for X in combinations(A, 4)} &
            {shape(X) for T in (B, C) for X in combinations(T, 4)})
got = set()
for label, T in (("B", B), ("C", C)):
    for Y in combinations(T, 3):
        for X in combinations(A, 3):
            if shape(X) == shape(Y):
                d, = dif(tuple(y for y in T if y not in Y))
                opts = tuple(sorted(dif(tuple(x for x in A if x not in X))))
                got.add((label, shape(Y), d, opts))
                assert d not in opts
assert got == {
    ("B", (0,4,9), 10, (1,13,14)),
    ("B", (0,4,11), 8, (3,14,17)),
    ("C", (0,1,8), 9, (2,3,5)),
    ("C", (0,4,11), 6, (3,14,17)),
    ("C", (0,4,9), 8, (1,13,14)),
    ("C", (0,3,9), 7, (1,11,12)),
}

trials = 0
feasible = set()
for b in A:
    S = tuple(a for a in A if a != b)
    for k in range(len(S)-1):
        for X in combinations(S[1:], k):
            P = norm((S[0],)+X)
            Q = norm(tuple(x for x in S[1:] if x not in X))
            for R in {Q, flip(Q)}:
                F = forbidden(P, R)
                for t in range(-20, 21):
                    T = tuple(sorted(P+tuple(q+t for q in R)))
                    assert (t not in F) == sid(T)
                    if t not in F:
                        feasible.add(T[-1]-T[0])
                    trials += 1
assert min(feasible) == 12
print(f"{trials} translation checks; optimal lengths 17 and 11; two-piece floor 12")
```

In the last check, any move reaching length at most 12 necessarily has its translation between -12 and 12; the tested range therefore includes all such moves.

## Prior-art audit delta

The [journal version](https://doi.org/10.1006/jnth.1994.1040) is indexed at [MTMT record 166824](https://m2.mtmt.hu/api/publication/166824), which displayed 20 citing articles when fetched. The outgoing link to their individual titles returned a cache miss; the OpenAlex DOI lookup and Semantic Scholar DOI citation endpoint also did not return usable contents. The direct Ulam PDF remained inaccessible. These are limits of this pass, not negative evidence about their contents and not a completed eligibility audit.
