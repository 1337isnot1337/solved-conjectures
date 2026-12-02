# Bounded deformation dimension without low-degree concentration

Erdős worker 1043, 2 December 2026. An obstruction to a proposed extraction argument for [Erdős #102](https://www.erdosproblems.com/102), pending independent review.

**Proposition.** There is a sequence of distinct rational points of the real projective plane with the following properties.

1. No four points of the sequence are collinear. Every $n$-point prefix determines $O(n)$ three-rich lines.
2. There is a fixed initial prefix of length $m_0$ such that each later point is the intersection of two distinct lines, each determined by two earlier points. Consequently the local dimension of the collinearity realization space of each prefix is at most $2m_0$.
3. For each fixed degree $d$, there is a finite bound $B_d$ such that every nonzero homogeneous real polynomial of degree at most $d$ vanishes on at most $B_d$ points of the entire sequence.

The distinction matters because the [rigidity theorem of Dvir–Garg–Oliveira–Solymosi](https://arxiv.org/abs/1610.08923) and [Currier–Solymosi–Yu, Corollary 2.5](https://arxiv.org/html/2409.06115v1) bound the deformation dimension of a large core in a triple-dense configuration. This proposition shows that bounded deformation dimension and capped collinearity alone cannot supply curve extraction. The sequence built below has sparse triples. A deduction using the positive density in addition to rigidity remains possible.

## Many admissible intersections at each step

Start with $m_0$ rational points on a nonsingular conic and let $m$ be the current size. Maintain the invariants that no line contains four sites and that there are at most $Km$ three-point lines, for an absolute constant $K$ chosen below. Write $\mathcal L$ for the distinct lines spanned by current points, and $M=|\mathcal L|$. The cap gives $M\ge\binom m2/3$. At every vertex of $\mathcal L$ the multiplicity is at most $m$. At an existing site this follows by choosing one other site on each line. At any other vertex the pairs of sites on different lines are disjoint, so the multiplicity is at most $m/2$.

For each dyadic $r$ with $K\le r\le m$, the Szemerédi–Trotter rich-point bound gives $O(M^2/r^3+M/r)$ vertices whose multiplicity is in $[r,2r)$. The bound applies in an affine chart avoiding the finite intersection set. Summing the number of line pairs at these vertices gives $O(M^2/K+Mm)$. Choose $K$ a sufficiently large absolute power of two and $m_0$ sufficiently large in terms of $K$. This contribution is then less than half of $\binom M2$. A vertex of multiplicity less than $K$ accounts for at most $\binom K2$ line pairs, so there are $\Omega_K(M^2)$ vertices of multiplicity between two and $K-1$.

Exclude existing sites and vertices on any current three-point line. A fixed spanned line contains at most $M-1$ vertices of the arrangement, one intersection per other spanned line, so this excludes at most $m+KmM=o(M^2)$ candidates. Increasing $m_0$ makes at least $c_K m^4$ candidates available at every step. Adding one such vertex creates at most $K-1$ three-point lines and preserves the cap. Any line that gains a third site was already spanned, and every spanned line through the new site previously had exactly two sites. All candidates are rational. [Szemerédi–Trotter](https://trotter.math.gatech.edu/papers/38.pdf)

This proves the first property for any sequence of admissible choices. Each new site's two defining secants give two marked collinear triples. In a neighborhood of the original prefix, the chosen secants stay distinct and the two defining pairs stay distinct. The marked incidences therefore express every later site as a successive rational function of the first $m_0$ sites. This proves the dimension bound for the possibly larger realization space defined by these marked constraints, hence also for the full set of collinear triples.

## Random choice keeps every fixed degree uniformly sparse

At each step choose uniformly from the available candidates. For every fixed nonzero homogeneous polynomial $F$ of degree at most $d$, the chance that the next point lies on its zero set is $O_d(m^{-2})$, conditional on the current point set. Indeed, each arrangement line that is not a component of the zero set meets it in at most $d$ points. There are at most $d$ arrangement lines that are components, and each contains at most $M-1$ vertices. At most $2dM$ candidate vertices lie in the zero set, whereas there are at least $c_Km^4$ candidates in total. This estimate also holds for a polynomial chosen using the history up to the current step.

Fix $d$ and put $D=\binom{d+2}{2}$. Use a canonical nonzero homogeneous vector for each rational projective point and its vector of evaluations of all degree-$`d`$ monomials. The condition that a polynomial vanish is independent of this choice of representatives. It suffices to count degree-$`d`$ equations, since an equation of smaller degree can be multiplied by a nonzero monomial. For every list $J$ of at most $D-1$ point indices, choose a nonzero degree-$`d`$ polynomial $F_J$ vanishing on those points using exact linear algebra once the last point of $J$ is revealed. Use a fixed nonzero polynomial for the empty list. When the latest index is $\ell$, the probability that there are at least $u$ later hits on $F_J$ is at most

```math
\frac{(C_d/\ell)^u}{u!}.
```

For indices past the seed this follows by multiplying the conditional bounds $C_d/(j-1)^2$ for any $u$ distinct future indices $j$ and summing over them. The tail sum of $1/(j-1)^2$ is $O(1/\ell)$. Treat lists entirely inside the seed at time $m_0$, so their later hits in this estimate begin after the seed.

For each $\ell\ge m_0$ there are $O_D(\ell^{D-2})$ nonempty lists of at most $D-1$ indices with latest index $\ell$, taking subsets in increasing order. For $u>D$ the sum of the displayed probabilities over all lists and all such $\ell$ converges. This sum tends to zero as $u\to\infty$ by dominated convergence, since the ratio of successive summands is bounded by $C_d/(m_0(u+1))$. The finitely many lists inside the seed and the empty list obey the same conclusion. Almost surely there is a finite uniform bound $U_d$ on the number of post-selection hits on any of these chosen $F_J$.

For an arbitrary nonzero degree-$`d`$ equation $F$, scan the points on its zero set in sequence order and keep indices of a greedy basis of their evaluation span. The rank increases at most $D-1$ times. Between increases, every hit has its evaluation vector in the span of the current basis $J$. Therefore it also lies on $F_J=0$. Each such interval has at most $U_d$ hits past the seed. In total there are at most $m_0+(D-1)+DU_d$ hits on $F$. The argument covers all $F$ at once. Taking the intersection of the probability-one events over positive integers $d$ proves the last property.

Cooper and Walters study the complete iterated closure under line intersections. Here the selection of a single admissible vertex at each step is what preserves a collinearity cap and avoids bounded-degree concentration. [Cooper–Walters](https://doi.org/10.1007/s00454-009-9208-9)

A finite exact control sampled and checked 30 legal intersections after a 24-point conic seed in each of three trials. Primitive integer homogeneous arithmetic found 61, 66, and 63 triple lines in the resulting 54-point sets, and no four-point lines. The count increased at each step by the exact number of old secants through the new vertex. The infinite uniform curve bound is supplied by the proof above.
