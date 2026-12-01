# Rank paths and field rigidity for nested planar crescents

Partial work for [Erdős #217](https://www.erdosproblems.com/217), tracked in [issue #1188](https://github.com/1337isnot1337/solved-conjectures/issues/1188). A planar crescent has no three collinear or four concyclic points; its positive distance multiplicities are exactly $1,\ldots,n-1$. This note concerns the construction that extends a crescent one point at a time. It does not assume that an arbitrary crescent has a crescent subset.

## One-step histogram

Let $P$ be a crescent of size $n$, and let $q$ extend it to a crescent of size $n+1$. Label the old distances by their multiplicities $j=1,\ldots,n-1$. Exactly one distance is new; label it $0$. Let $a_j$ be the number of edges from $q$ of label $j$. Every such number is at most three, by the no-four-concyclic condition. The final rank of label $j$ is $j+a_j$.

More generally, for a prescribed list of increments with $0\le a_j\le3$, the final ranks are precisely $1,\ldots,n$ if and only if the positive increments form a single path from $0$ to $n$ with steps in $`\{1,2,3\}`$: at each nonterminal path vertex $j$, the next is $j+a_j$, and all other increments are zero.

Indeed, for each integer cut $k$ in $0,\ldots,n-1$, the count of initial ranks at most $k$ is $k+1$, and the count of final ranks at most $k$ is $k$. Thus exactly one half-open interval $[j,j+a_j)$ covers each cut. The nonempty intervals therefore tile $[0,n)$ in order. Conversely such a tiling gives the same cut counts for the final ranks, which recover the full histogram. For $n\ge4$, the first old length used at $q$ has old rank $`a_0\in\{1,2,3\}`$. In fact every interior block of three consecutive old ranks contains a used rank, since the step size is at most three. Not all assignments of the new edges among old distances are eligible.

## A finite extension set and no growth of the coordinate field

There are at most three edges from the new point whose length is not old. For $n\ge5$, fix any five old anchors. The new point belongs to old-radius circles about at least two of them. For a pair of distinct anchors and two radii, two circles intersect in at most two points. In particular, there are at most $20(n-1)^2$ possible extensions of a given crescent.

For $n\ge6$, choose affine coordinates relative to any noncollinear triple in $P$ and let $K$ be the field generated over the rationals by the squared distances of $P$. The origin and the two basis vectors are given by the anchor triple. Their Gram matrix $G$ has entries in $K$, by polarization. All old points have affine coordinates in $K^2$: subtract their squared-distance equations at the origin and the two other basis anchors and invert $G$. For the new point, at least three of any six fixed old anchors have squared distances in $K$. Subtract the equation at one matched anchor from those at the other two. In affine coordinates the coefficients are twice the products of the anchor differences with $G$, and the constant terms are also in $K$. The coefficient matrix is invertible since the three matched anchors are noncollinear and $G$ is nonsingular. The new affine coordinates consequently lie in $K^2$ and its squared distances to all old points belong to $K$. By induction no chain of one-point crescent extensions starting at size six or greater can enlarge its original squared-distance field. This does not bound denominators or heights inside that field.

## Comparing two nested crescents without intermediate assumptions

If two crescents have sizes $n$ and $n+t$, with the first a subset of the second, give the $t$ new lengths initial rank zero. For each length assign an interval from initial rank to final rank, omitting empty intervals. At the cut $k$, the exact number of covering intervals is $t$ for $0\le k<n$, and $n+t-1-k$ for $n\le k\le n+t-1$. This again follows by subtracting the counts of ranks at most $k$. At each intermediate rank $1,\ldots,n-1$ the number of intervals ending equals the number starting (an unchanged rank contributes neither); at ranks $n,\ldots,n+t-1$ there is exactly one interval ending. The intervals can therefore be chained into $t$ paths from the $t$ zeros to the distinct endpoints $n,\ldots,n+t-1$. This path decomposition need not be unique and does not give intermediate crescent subsets.

## Exact check and remaining gap

The [coordinates in Burt et al., Figure 1](https://arxiv.org/abs/1509.07220) give Palásti's eight-point example. The companion script enumerates the points from three matched anchors among six, solving over the rationals in coordinates with scaled squared norm $3a^2+b^2$. There are 86 distinct candidates even before checking general position, of which 38 have at least five edges with old lengths. None passes both the exact rank path and the no-four-concyclic radial cap. The script also compares the rank path to direct histogram sorting on 349,524 increment vectors. This is only a check of the reduction, not a new all-configurations result for size nine; see [Wang's size-nine nonexistence proof](https://arxiv.org/abs/2611.03688).

A proof of eventual nonexistence would still need to control crescents that cannot arise by extending smaller ones. These arguments impose no bound on the size of a standalone crescent.
