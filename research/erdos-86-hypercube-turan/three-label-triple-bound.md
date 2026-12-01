# A half-density bound for one three-label rule

Let each vertex of $Q_n$ have an arbitrary label in $`\{0,1,2\}`$. Retain an edge when its labels, from the endpoint with zero in the edge direction to the endpoint with one there, are in
```math
R=\{(0,1),(0,2),(1,0),(1,1)\}.
```
If the resulting graph is square-free, its density is at most $1/2+o(1)$, uniformly over the labeling. The argument uses rooted triple counts. [Face balance and rooted pairs](three-label-face-obstruction.md) alone leave a gap for this exact rule.

## Certificate inequalities

For a labeled 3-cube $L$ with a square-free retained graph, let $e(L)$ count its retained edges. For each labeled square type $F$, let $d_F(L)$ count its occurrences in zero-side faces minus its occurrences in one-side faces. A square type records the labels at the bottom, the two middle vertices in sorted order, and the top.

For a vertex $x$ of $L$, let $T_x$ be the sorted triple of its neighbor types. A neighbor type records the bit of $x$ in that direction (zero for upward and one for downward) and the neighbor label. Thus there are six types, numbered zero through five with the upward types first.

The [integer certificate](rooted-triple-dual.json) gives a positive scale $s$, face coefficients $c_F$ and root coefficients $z_{a,T}$, with two properties.

**Condition 1.** Every eligible labeled cube satisfies

```math
s e(L)\le 6s+\sum_F c_F d_F(L)+\sum_{x\in L} z_{L(x),T_x}.
```

**Condition 2.** Fix a root label $a$ and two populations of ten labels each, one for the upward directions and one for the downward directions. Choose three independent fair orientations. In each population draw as many labels as specified by those orientations, uniformly without replacement within that population. The expected value of $z_{a,T}$, where $T$ is the resulting sorted triple of types, is nonpositive.

The [verifier](verify_rooted_triples.py) checks the first inequality for all square-free labelings among the $3^8$ ways to label a cube. For the second it checks every pair of three-part compositions of ten, for each root label. It computes the exact hypergeometric probabilities up to a common positive factor using falling factorials and integer arithmetic. Certificate construction used linear optimization with a relaxation given by the finite populations. The verifier does not invoke the optimizer.

## Transfer to arbitrary dimensions

Take a uniform coordinate 3-cube of $Q_n$. The expected number of retained edges is 12 times the ambient density. The expected value of each $d_F$ tends to zero uniformly in the labeling. To see this, sample the free coordinates of a square, the fixed bit string outside them, and then a uniform third coordinate. The difference between the probabilities of a zero and a one in that third coordinate, conditional on the fixed bit string, has expected absolute value at most $1/\sqrt{n-2}$.

For the root sum, choosing a uniform vertex of this random 3-cube is equivalent to taking a uniform ambient root and three uniform distinct directions. Replacing the directions by independent directions changes the distribution by a term of order $1/n$. Conditional on the ambient root $x$, the upward directions form a fraction $1-\lvert x\rvert/n$ of all directions. The expected absolute difference from one half is at most $1/(2\sqrt n)$. We may therefore sample each orientation as a fair bit and then sample from the empirical label probabilities for that orientation at $x$, changing the expectation of any fixed root coefficient by $o(1)$. If one orientation is absent at a vertex, use any label distribution for it in this comparison.

These independent draws at a root have nonpositive expected coefficient by the finite-population check. To obtain the same law, sample ten independent labels for the upward population according to its empirical probabilities and ten for the downward population according to its probabilities. For each set of chosen orientations, drawing distinct positions from the random populations gives independent labels with the desired distributions. The expected coefficient is a mixture of the expectations checked in condition 2, so it is nonpositive.

Taking expectations in condition 1 gives at most $6s+o(1)$ on the right, and hence a uniform asymptotic bound of one half. All error terms tend to zero with an implied constant depending only on the certificate.

This proves the bound for the displayed rule, with arbitrary vertex labels. Other rules on three labels and unrestricted square-free subgraphs remain outside the argument.
