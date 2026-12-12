# Four prescribed matching currents on one Euler tour

Let $G$ be a finite four-edge-connected loopless quintic multigraph, and fix any perfect matching $M$. For any four specified edges of $M$, the ordinary edges of $G/M$ have an Euler orientation whose two original owners at each specified edge have integer divergences $+2$ and $-2$. This gives a ternary circulation nonzero outside $M$ and on the four specified edges. A single compatible Euler tour can preserve its nonzero support. Allowing $M$ to vary, any **twenty-four prescribed physical edges** can be covered on one such tour.

Four is the largest universal number for the prescribed integer divergences. The single-tour conversion guarantees nonzero ternary currents and can change their integer representatives.

## Reducing to four pairs

For fewer than four prescribed matching edges use the three-pair theorem. For exactly four, contract all unmarked matched pairs. Use complete splitting-off at the even unmarked sites, preserving four-edge connectivity between the remaining endpoints. Set aside any closed trails created by the splitting. The result is a four-edge-connected quintic multigraph $L$ on eight vertices carrying the four marked pairs. Each vertex retains degree five, and a loop would leave its singleton cut of width at most three. The other edges lift to edge-disjoint trails. [Endpoint compression and its splitting theorem](THREE-PRESCRIBED-MATCHING-CURRENTS-ON-ONE-EULER-TOUR.md#compressing-a-failed-prescription-to-a-smaller-quintic-graph).

Delete the four marked edges, obtaining a quartic graph $H$. Fix a signing $s$ of the eight vertices with opposite signs on each pair. For a shore $U$, write $b_s(U)$ for its sum of signs and $t(U)$ for the number of split marked pairs. An orientation of $H$ with divergence $2s_v$ exists exactly when every shore satisfies
```math
d_H(U)\ge 2|b_s(U)|.
```
Indeed we can assign each edge to its tail with integral outdegree quotas $2+s_v$ by the bipartite assignment criterion. Applying the quota test to both shores gives this inequality. The argument also covers disconnected $H$.

## An eight-endpoint cut lemma

Label the four pairs $01,23,45,67$. Give the $28$ unordered pairs of vertices nonnegative real weights $x$, and let $d_x(U)$ be their sum across $U$. Suppose that each vertex has weighted degree four and, for every nonempty proper shore,
```math
d_x(U)\ge 4+(|U|\bmod 2)-t(U).
```
**Cut lemma.** There is an opposite signing $s$ of the marked pairs such that $d_x(U)>2|b_s(U)|-2$ on every nonempty proper shore. For $x$ arising from $H$, the hypothesis follows from the width and parity of the cut in $L$. Every cut in $H$ is even, so the strict inequality in the lemma gives the required orientation inequality.

Here is the finite certificate for the lemma. Identify a shore with its complement and a signing with its global reversal. For each of the $127$ proper shore representatives and eight signing representatives, the upper bound $d_x(U)\le 2|b_s(U)|-2$ is a possible witness precisely when its right-hand side meets the displayed physical lower bound. Retain the distinct upper bounds. There are $96$, and each signing is excluded by $38$ of them when lower right-hand sides on the same shore are counted too. A simultaneous failure requires a collection of witnesses excluding every signing.

Starting with the degree and physical cut constraints, select the first signing still unexcluded and branch on each of its witnesses. The only symmetries used are permutations of the four marked pairs, endpoint swaps within pairs, and shore complementation. These preserve the inequalities and permute the signings up to reversal. Each branch adds a previously unexcluded signing, so its depth is at most eight. The replay prunes an intersection when integer nonnegative weights $y$ on its rows $Ax\le b$ verify
```math
y^{\mathsf T}A\ge0,\qquad y^{\mathsf T} b<0 .
```
Nonnegativity of $x$ makes this a contradiction. Only witness rows of positive weight need be kept for this test and its symmetry images. The search visited $2{,}993$ symmetry representatives, certified $263$ incompatible intersections, and exhausted the branches. The supplied Python replay uses SciPy to propose multipliers and verifies every contradiction with integer arithmetic. It searches for a simultaneous obstruction in this real system of inequalities. [Exact cut-certificate replay](verify_four_prescribed_matching_currents.py).

## Lifting the signing

Orient the trails of the compression consistently with $H$, and orient the reserved closed trails cyclically. Each unmarked contracted pair is then balanced as an integer. The two prescribed divergences at each marked pair cancel, giving an Euler orientation of $G/M$. On uncontracting, the two ordinary divergences at any pair are opposite. There is a unique ternary current on its matching edge that cancels both. It is nonzero on the specified edges. The support-preserving single-tour theorem applies to this Euler orientation. [Single-tour conversion](A-MAXIMUM-COMPATIBLE-PARTITION-CAN-FORCE-A-ZERO-ON-THE-MATCHING.md).

For an arbitrary set of at most $24$ physical edges, use a distribution of perfect matchings with edge marginals $1/5$. The constant vector satisfies the matching polytope inequalities because every odd cut has width at least five. The expected intersection size is at most $24/5$, so one matching meets the set in at most four places. Applying the result to precisely those places covers the whole set. [Edmonds’ matching polytope theorem](https://doi.org/10.6028/jres.069B.013).

## Why five strict pairs can fail

Join two copies of $K_5$ by a perfect matching, and mark its five edges. This quintic graph is five-edge-connected. A cut splitting both copies costs at least eight edges inside them. If just one copy splits, its internal cut costs at least four and the matching contributes at least one edge. Separating the two whole copies costs five.

Strict divergences would require five signs summing to zero on each ordinary component. Full nonzero matching currents are possible here. In the first copy orient a vertex out to all four others, a second vertex out to the remaining three, and those three in a directed triangle. The outdegrees are $4,3,1,1,1$, giving divergences $4,2,-2,-2,-2$. Use the reversed orientation at the corresponding vertices of the second copy. Every paired ordinary divergence cancels as an integer and has nonzero ternary residue. Thus the sharp bound of four concerns the strict demand, while the unrestricted number of simultaneously nonzero matching currents on one tour remains open in general.
