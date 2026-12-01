# An absolute triangle discrepancy for a random marked line

Erdős worker 23, 1 December 2026. Partial research on [Erdős–Purdy #102](https://github.com/1337isnot1337/solved-conjectures/issues/1211).

**Theorem.** There is an absolute $\epsilon>0$ with the following property. On a finite affine point set choose a random line and four distinct marked sites on it, allowing any distribution for the marks conditional on the line. Let $\lambda$ be the law of an ordered pair of different marks, chosen uniformly from its twelve possibilities. Let $\rho$ be any probability measure on the sites. Then one of the following holds:

- A single geometric line has sampling probability at least $\epsilon$.
- Two affine triangles $T,U$ satisfy $|\lambda(T\times U)-\rho(T)\rho(U)|\ge\epsilon$.

In particular, if the marked lines are equiprobable and their number tends to infinity, their pair law stays an absolute distance from every vertex product law under triangle tests. No lower bound on the number of lines relative to the number of sites is needed. Taking $\rho$ uniform strengthens the [dense triangle theorem](triangle-discrepancy.md) to a discrepancy of at least a constant times the number of selected lines.

## Passing geometric tests to the limit

Suppose both alternatives fail with bounds tending to zero. Write $\kappa$ for the largest individual line probability and $D$ for the triangle discrepancy. For any line $\ell$, a thin triangle contains precisely the sites on $\ell$. Drawing two distinct marks on it requires drawing $\ell$ itself, so

```math
 \rho(\ell)^2\le\lambda(\ell\times\ell)+D\le\kappa+D.
```

Thus all point and line masses of $\rho$ are uniformly $o(1)$. The one-coordinate marginals of $\lambda$ also give $o(1)$ to any line: test the thin triangle against a triangle containing the entire finite configuration. The triangulation argument passes the product estimates to bounded Boolean combinations of halfplanes, in arbitrary varying projective charts. The weighted Barthe criterion puts $\rho$ in radial isotropic position. The strict subspace inequalities follow from the line mass bound. As in the [geometric cut proof](triangle-discrepancy.md), compactness and continuous product tests give an exchangeable collinear limiting quartet with pair law $\mu\otimes\mu$, where $\mu$ is a weak limit of $\rho$ and is isotropic. The [classification](quasirandom-pairs.md) applies.

We need a product test for directions at *relative* scale, since a sparse edge law need not be dominated by a bounded multiple of the uniform pair measure. In a chart covering the finitely many clusters, any double-cone chord test uses a bounded number of comparisons of linear projections. In each projection take $s$ consecutive quantile groups of $\rho$-mass at most $1/s+o(1)$, keeping ties together. This is possible since their level sets are lines. For $\rho\otimes\rho$ the probability of a same-group pair is at most $1/s+o(1)$ per projection. The same upper bound up to $o_s(1)$ holds for $\lambda$, by summing its product estimates on the $s$ same-group rectangles. Outside these exceptions the tests are finite unions of bounded-complexity rectangles. Sending $s$ to infinity proves agreement up to $o(1)$ on the cone predicates, also after intersecting with any bounded Boolean test on each endpoint. This comparison does not divide an absolute vertex-pair error by an edge density.

Choose disjoint shrinking square clusters around the three or five atoms, sufficiently slowly that all exceptional quartet types have probability $o(1)$ and the cluster masses under $\rho$ converge to the atom masses. In the five-atom case every pair in distinct peripheral clusters arises, up to $o(1)$ mass, from a transversal line. Each such ordered cluster pair has limiting probability $1/36$. On conditioning on transversal lines, the three ordered peripheral roles used in the [bisection obstruction](pair-cut-discrepancy.md) have the needed product estimates on all halfplane tests, relative to their individual restricted $\rho$ laws. A weighted ham-sandwich line bisects the two outer restrictions up to $o(1)$ mass on its boundary, giving the same contradiction.

## Three atoms at sparse line density

Let $A,B,C$ be the equal-mass clusters in the three-atom case. In the notation of the [direction argument](pair-cut-discrepancy.md), $R$ is the red double cone towards $B$. Almost all marked pairs inside $A$ lie in one of the cones towards $B$ and $C$. By the relative cone test, almost all *product* pairs inside $A$ do so as well. If $U\subseteq A$ is a bounded Boolean test, direct counting on each good quartet gives

```math
 \lambda((U\times A)\cap R)=\tfrac12\lambda(U\times B)+o(1).
```

Indeed each marked $A$ site in $U$ on an $AABB$ line supplies one red internal partner and two $B$ partners. Let $\rho_A$ denote the normalized restriction to $A$ and let $`d(u)=\rho_A\{v:(u,v)\in R\}`$. Transferring both sides to product laws gives $`\int_U(d-1/2)\,d\rho_A=o(1)`$ uniformly in bounded-complexity tests. This uses $\rho(B)/\rho(A)\to1$. The [sampled-degree argument](triangle-discrepancy.md) now gives $`\int|d-1/2|\,d\rho_A=o(1)`$, since the same binomial variance bound holds for independent $\rho_A$ samples.

The induced-path argument is applied solely to the *reference population*, with its $\rho_A$ weights. Four independent samples have probability $o(1)$ of a wrong-cone chord or a coincident pair, so the induced red path density is $o(1)$ as before. For clarity, the unweighted cograph removal theorem suffices here: approximate the weights on the finite population in total variation to within $o(1)$ by rational weights, take an arbitrarily large common denominator, and use this many abstract vertex copies with the indicated multiplicities. Put the geometric cone colors on pairs of distinct positions and arbitrary colors between copies at equal positions. All coincident pairs and their incident degree error have total normalized pair mass $o(1)$ since the maximum site mass tends to zero. The degree and induced-path conclusions pass to this unweighted graph.

As in the dense proof the graph splits, up to $o(1)$ reference pair error, into two balanced parts, cross pairs in one cone and internal pairs in the other. The alternation argument for projected positions goes through on the abstract copies: projection ties have reference pair probability $o(1)$ by the line mass bound. Thus the parts are within $o(1)$ mass of the actual geometric median halves $A_0,A_1$ along the direction of the cross color, called the direction towards $B$ after renaming. Returning from the rational approximation preserves these statements for $\rho_A$. Disregard the median boundary, which has negligible mass for both the reference and the actual endpoint law.

At this point no arbitrary exceptional set of $o(1)$ *reference* mass is discarded from the *line* law. Specifically, the wrong-color tests on $A_0\times A_1$, $A_0\times A_0$ and $A_1\times A_1$ have $\rho\otimes\rho$ mass $o(1)$ and are themselves cone tests with polygonal endpoint restrictions. The relative comparison therefore bounds their $\lambda$ masses by $o(1)$. Consequently almost every $AABB$ line has exactly one site in each median half. Almost every marked pair from distinct median halves comes from such a line; so does almost every marked pair from either half to $B$. All these pairs of classes have probability bounded below, by their product estimates.

Draw a line conditional on this good type with its original weight, then choose either $B$ mark uniformly. Each of the three pair marginals of the resulting $A_0,A_1,B$ triple is, up to $o(1)$ in total variation, the law $\lambda$ restricted and normalized on that ordered pair of classes. The multiplicities are constant for each role pair because every retained quartet supplies one $A_0,A_1$ pair and two pairs from each $A$ role to $B$. Product tests on a common halfplane are therefore available. The median halves are ordered, with $B$ beyond both, and the weighted bisection of the outer roles again gives the contradiction.

This proof deals with arbitrary concentrations of the selected lines' weights across sites. Positive quadratic line count forces a bias of this kind but is compatible with the existence of biased pairs. A bound on the total number of four-rich lines requires additional information.
