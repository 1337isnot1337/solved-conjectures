# Uniform separation from the row construction

[Three-uniform endpoint](README.md) · [Counts and deficit](links.md) · [Two-row bound](two.md) · [Finite restrictions](diffuse.py) · [Issue 1383](https://github.com/1337isnot1337/solved-conjectures/issues/1383)

**Partial theorem on the jump at $`2/9`$, 12 December 2026.** The bound below rules out a proposed way to approach the first positive Lagrangian. It applies even if the number of rows grows without bound, their masses differ, and the old edges themselves are changed. The hypothesis on the changes is a test on three sampled rows. We do not know how to remove this test.

## Statement

Use nonnegative weights of total three, and let $`L(G)`$ be the maximum of the sum $`P`$ of the edge products of the simple 3-graph $`G`$. A vertex-minimal witness has $`L(G)>1`$ and every proper induced subgraph has maximum at most one. Write $`x`$ for any maximizing weighting.

A row is an ordered triple of distinct vertices, with positions called colors $`a,b,c`$ in cyclic order. A distribution $`s`$ on rows has marginals $`u_v=\Pr(v\text{ is in the sampled row})`$. In particular $`\sum_v u_v=3`$. Draw three rows independently with replacement and discard exact repeats. The test succeeds if the remaining rows are disjoint and the following edges are all present, with subscripts denoting rows.

* All rainbow triples within a row and on three different rows.
* $`a_i b_i b_j,b_i c_i c_j,c_i a_i a_j`$ for $`i\ne j`$.

These are the edges of [the boundary construction](../THREE.md) on the sampled rows. Let $`p`$ be the failure probability. The definition permits overlapping rows in the distribution.

**Theorem.** There is an absolute $`\eta>0`$ such that for every vertex-minimal witness with more than eight vertices and every row distribution,

```math
\lVert x-u\rVert_1+p\ \ge\ \eta .
```

In particular there is a uniform separation from every balanced weighting of every exact copy of $`H_n`$. The test also applies to a blow-up with diffuse row masses. Draw the row index and then one representative from each of its three cells. The chance of repeating an index is at most three times the largest index mass. Thus even if some prescribed edges are missing, the theorem applies whenever their probability of detection on three draws tends to zero. The constant is not optimized or made explicit here.

### Proof strategy

We argue by contradiction along a sequence for which the left side tends to zero. All small errors below tend to zero along this sequence. We first eliminate any row of positive limiting mass. For diffuse rows, a nearly optimal link has to agree with one color on almost all pairs of sampled rows. The second variation at the actual maximum upgrades this statement about individual vertices to a statement about **every** pair. Finally a sum of three derivatives per row cannot have the strict excess required at that maximum.

Only three elementary forbidden configurations are used in the finite checks. These are three edges on four vertices, an edge in the neighborhood of a pair, and at least five edges on five vertices. Each is a witness by the [earlier calculation](../THREE.md#one-new-vertex).

## 1. Sampling and heavy rows

Every maximizing coordinate is positive by minimality and all partial derivatives at $`x`$ equal $`L(G)`$ by transfers and Euler's identity. Every vertex pair lies in an edge, since otherwise its combined mass could be put on one endpoint. A set of rows passing the edge conditions actually induces exactly the prescribed graph. An additional edge on two rows increases the value at their equal balanced weighting. For an extra edge on three rows, keep two rows and the third vertex. That vertex already has derivative one at the equal weighting on the two rows before adding this edge, so the extra edge gives a witness on seven vertices. Both are impossible.

Take $`K\to\infty`$ sufficiently slowly that $`K^3p=o(1)`$. With probability tending to one the distinct rows among $`K`$ independent draws form an induced copy of $`H_n`$ for their number $`n`$. This follows by the union bound over triples of draw positions. Give each distinct row mass parameter its empirical frequency $`s'_i`$. The expected sum of squared errors $`\sum_i(s'_i-s_i)^2`$ is at most $`1/K`$, including undrawn rows.

We will use the following observation for any choice of vertex $`v`$ with $`u_v=o(1)`$, additionally slowing $`K`$ so that $`Ku_v=o(1)`$. With probability tending to one the sample avoids $`v`$. The expected link value at its empirical marginal vector is the link value at $`u`$ plus $`O(1/K)`$. Indeed in its quadratic expansion pairs of distinct draws are independent and the diagonal fraction is $`1/K`$ with uniformly bounded contributions. The link value at $`u`$ is at least $`1-o(1)`$, by its value $`L(G)`$ at $`x`$ and the [derivative bound](README.md#3-proof-of-the-local-theorem). On successful samples avoiding $`v`$, the empirical link value is at most one by the [one-vertex theorem](../THREE.md#one-new-vertex). All other outcomes have bounded link value. Consequently the deficit $`-F(s')`$ on successful samples tends to zero in probability. The same reasoning works for any vertex sequence satisfying the stated marginal condition.

Suppose some row $`i`$ has probability bounded below along a subsequence. It is an edge, and conditional on drawing it first the test succeeds with probability tending to one. Some vertex $`v`$ completes no pair of this row. Indeed if every vertex completed a pair, color each by the omitted position. Pairs of equal colors have no completion in the row and pairs of distinct colors have at most one, by [the row derivative argument](links.md#varying-the-number-of-rows). The sum of the three row derivatives could not exceed three. The chosen $`v`$ has $`u_v=o(1)`$, because every vertex of every row compatible with $`i`$ completes a pair in it.

In the empirical sample the mass of $`i`$ stays bounded below with high probability. The matching calculation in [the variable row estimate](links.md#varying-the-number-of-rows) applies with $`d_i=0`$ and $`h=\sqrt{-F(s')/c_0}`$, where $`c_0=1-1/\sqrt2`$. To recall the argument, the unmatched residual of $`i`$ is at most $`h`$, so if $`s'_i>2h`$ it is paired by a cross count four. Its partner differs in mass by at most $`h`$ and the mass outside the pair is at most $`(1+2c_0)h`$. This calculation only needs the lower bound on $`s'_i`$, not maximality, and works also for one or two sampled rows. Thus two empirical frequencies approach halves. The squared-error bound gives two actual row probabilities approaching halves, on a compatible pair of rows. Their marginal vector with weights $`1/2,1/2`$ is within $`o(1)`$ in total absolute difference of $`x`$. This contradicts the [two-row exclusion](two.md).

We now have $`\max_i s_i=o(1)`$. Two independent rows meet with probability at most $`p+\sum_i s_i^2=o(1)`$, so $`\max_v u_v=o(1)`$ as well. In subsequent empirical samples we take $`K`$ slowly enough that all drawn rows are distinct and avoid any specified bounded set of vertices with high probability.

## 2. Individual vertices have a color

For a vertex $`v`$ and two independent sampled rows, record the set of position pairs which form an edge with $`v`$. We show that for some color $`t=t(v)`$ the resulting mask is, with probability $`1-o(1)`$,

```math
M_t=\{(b,c): b,c,t \text{ are pairwise distinct colors}\}.
```

Here and below all such estimates are uniform in the vertex or fixed-size tuple of vertices involved. It suffices to prove them for arbitrary sequences of choices, since one could otherwise choose a worst tuple in each graph.

### Almost all cross counts are two

First work deterministically with a link on $`K`$ distinct rows of $`H_K`$, with the forbidden configurations absent and with link value tending to one at $`r_i=1/K`$. We use the $`d_i,e_{ij},F`$ of [the deficit proof](links.md). Lower every count four to two by deleting two pairs. As those pairs of rows form a matching, the change in $`F(r)`$ is $`O(1/K)`$. The modified link still obeys the local restrictions and $`F\le0`$ on the entire nonnegative orthant.

Write $`g_i=\partial_i F(r)`$. Homogeneity gives $`\sum r_i g_i=2F(r)=o(1)`$. Also $`g_i\le o(1)`$ uniformly, since $`F(r+\theta e_i)\ge F(r)+\theta g_i-\theta^2`$ for the coordinate vector $`e_i`$ and all $`\theta>0`$. Thus outside a set of $`o(K)`$ exceptional rows we have $`\lvert g_i\rvert=o(1)`$, by the mean bound on their absolute values.

Call two rows adjacent when their cross count is three. Among nonexceptional rows choose $`i`$ of largest normalized degree $`D_i`$ within that set, dividing the number of neighbors by $`K`$. For a nonexceptional neighbor $`j`$ of $`i`$, the other nonexceptional neighbors of $`i`$ have count at most one with $`j`$ except possibly a single partner of count two, by the [earlier matching argument](../THREE.md#from-local-restrictions-to-arbitrary-size). If $`Z_j`$ counts those of cross count zero with $`j`$, then

```math
-o(1)\le g_j\le D_j-D_i-Z_j/K+o(1)\le -Z_j/K+o(1).
```

The omitted diagonal and the possible partner cost $`O(1/K)`$, and the exceptional rows cost $`o(1)`$. If $`D_i`$ stayed positive along a subsequence, we could select three neighbors of $`i`$ with pairwise positive counts, by greedily avoiding $`o(K)`$ rows at each step. This is impossible. The [four-row star test](diffuse.py) starts with three counts three out of the center, keeps one pair between each two leaves and excludes all 126 candidates surviving the three-row restrictions.

So the proportion of pairs of count three tends to zero. Since $`F(r)=o(1)`$ and the diagonal term is $`O(1/K)`$, the proportion of counts below two also tends to zero. Restoring the matching proves the assertion for the original link. Applying this deterministic implication to the empirical samples of Section 1 shows that two independent rows have count two with probability $`1-o(1)`$, by exchangeability of the draws and boundedness of the bad fraction.

### Ramsey reduction for the masks

For a fixed sufficiently large integer $`k`$, take $`k`$ independent rows. With probability $`1-o(1)`$ they induce $`H_k`$, avoid $`v`$ and all their cross counts for $`v`$ are two. Order the rows by draw position. Color each pair by the two-element mask read in this order, one of $`\binom92=36`$ choices. By the finite Ramsey theorem we can find 73 rows with the same mask, taking $`k`$ at least the corresponding Ramsey number.

The [homogeneous-pattern test](diffuse.py) on four rows forces this common mask to be one of the three $`M_t`$. These masks are symmetric. For a test row outside the 73, read its masks to them with the test row first. Some mask occurs at least three times. The same test shows that this repeated mask is either $`M_t`$ or $`N_t`$, where $`N_t`$ is the mask for a copy of the test row's own vertex of color $`t`$. Explicitly, for $`t=a`$ these masks are

```math
M_a=\{(b,c),(c,b)\},\qquad N_a=\{(b,b),(c,a)\}.
```

The other cases follow by rotation. Using two occurrences and any third homogeneous row forces its mask to be the same. Using two homogeneous rows and two test rows shows that the two test rows cannot both use $`N_t`$, and that any two rows using $`M_t`$ have mask $`M_t`$ between them. These checks ignore all internal pairs.

Thus all but at most one of the $`k`$ rows give the same ordinary pattern on their mutual pairs. The first two disjoint pairs of draw positions have identical masks of the form $`M_t`$ except with probability at most $`4/k+o(1)`$, by exchangeability. Indeed the exceptional row, if present, is uniquely determined by the masks, as is the ordinary color. The two pair samples are independent. Letting $`k`$ be arbitrarily large gives $`\sum_t\Pr(M_t)^2\to1`$, which proves the claimed concentration on a single color for each vertex.

## 3. Every pair has a prescribed completion behavior

Call a row good if, with it fixed as the first draw, the probability that the next two draws give a failed test or any repeated row is $`o(1)`$. More precisely take the square root of the unconditional probability of this union as the cutoff. The good rows have probability $`1-o(1)`$ by Markov's inequality. Each is an edge. Each vertex on a good row has the color of its position there, since the other two draws give exactly that ordinary mask with probability $`1-o(1)`$ by the test. Therefore the total $`x`$-weight of each color is $`1+o(1)`$.

For vertices $`v,w`$ set $`H_{vw}=\sum_{q:vwq\in G}x_q`$, with zero diagonal. This is the Hessian of $`P`$ at $`x`$. It is nonpositive as a quadratic form on the subspace of sum zero. Also $`Hx=2L(G)\mathbf 1`$ by homogeneity. Thus the matrix

```math
J-\frac{3}{2L(G)}H
```

is positive semidefinite, where $`J`$ has every entry one. Indeed it vanishes on $`x`$, and is positive semidefinite on the subspace of sum zero. It is a Gram matrix of unit vectors $`z_v`$ with squared distances $`3H_{vw}/L(G)`$.

By the single-vertex mask conclusion, for $`v`$ of color $`a`$ the sum $`\sum_{w\in a}x_w H_{vw}`$ is $`o(1)`$, while the corresponding sums for each of the other colors are $`1+o(1)`$. To see this, sample two rows, sum the link indicator over their positions restricting the first to the specified color, then use the marginal interpretation of $`u`$ and $`\lVert x-u\rVert_1=o(1)`$. For two vertices of the same color their mean squared distances to a random vector of that color are both $`o(1)`$. By the triangle inequality their mutual distance is $`o(1)`$ uniformly. Applying the triangle inequality again to the other colors, and using the corresponding averages, gives

```math
H_{vw}=
\begin{cases}
o(1)&t(v)=t(w),
\\ 1+o(1)&t(v)\ne t(w).
\end{cases}
```

Here $`1\lt L(G)\le 27/6`$, so the comparison of distances and codegrees is uniform.

For $`v,w`$ of distinct colors $`a,b`$, the neighborhood of the pair is concentrated in **one** color. To prove this, the single-vertex conclusion says that any vertex of color $`a`$ completes all but $`o(1)`$ in product weight of the pairs of colors $`b,c`$, cyclically. If the pair $`v,w`$ had neighbors of weight bounded below in both colors $`b,c`$, two such neighbors would complete an edge with $`v`$. This gives three edges on four vertices. Similarly colors $`a,c`$ are impossible together. If the two colors are $`a,b`$, choose neighbors $`r,s`$ of these respective colors and a vertex $`q`$ of color $`c`$. We can arrange that $`vsq,wrq,rsq`$ are all edges. Each condition fails with probability $`o(1)`$ under independent weight-proportional choices from sets of mass bounded below. Together with $`vwr,vws`$ this gives five edges on five vertices. All vertices can be taken distinct since $`\max_v x_v=o(1)`$.

Label the pair by the unique color containing $`1-o(1)`$ of its neighbor weight. Equivalently it has a completion at that position of a random row with probability $`1-o(1)`$ and no other completion there with probability $`1-o(1)`$. Same-color pairs have no completion in a random row with probability $`1-o(1)`$. These conclusions hold simultaneously for any bounded list of specified pairs, by the union bound.

A cross-color pair is **ordinary** if labeled by the third color. Otherwise draw an arrow toward the endpoint of the labeling color. The arrow is forward if its colors follow the cyclic order $`a,b,c,a`$, and reverse otherwise.

### Two consequences of the labels

* A directed path of length two on three different colors cannot have an ordinary pair between its ends. Indeed suppose $`v\to w\to z`$ on colors $`a,b,c`$ in that order, now using the letters just as three distinct names. If $`vz`$ is ordinary, choose a vertex $`w'`$ of color $`b`$ completing both $`vw`$ and $`vz`$. There is a vertex $`z'`$ of color $`c`$ completing $`wz`$ and $`vw'`$. The choices are possible together since the two label conditions for $`w'`$ and the label condition for $`z'`$ hold with probability $`1-o(1)`$, and the single-vertex link of $`v`$ contains almost every pair $`w'z'`$. Then the pair $`vw'`$ has neighbors $`w,z,z'`$ forming an edge.
* Two different vertices of the same color cannot have identical labels to every vertex of the other two colors. No third vertex of their color could complete them, since they and that third vertex would all complete a common pair in the other colors by Section 2. This gives an edge in a pair neighborhood. If a vertex of another color completed them, the identical labels to it would give a common further completion, hence three edges on four vertices. This contradicts pair coverage.

## 4. How a vertex can meet the good rows

Fix a good row $`i`$ and a vertex $`v`$ outside it of color $`t`$. Sample three additional rows. With probability tending to one the four rows together induce $`H_4`$. Indeed the test works on each triple involving $`i`$ by goodness, and on the other triple by the original hypothesis. We may require simultaneously that the three random rows avoid $`v`$, have mutual masks $`M_t`$ for $`v`$, and realize the labels from $`v`$ to all three entries of $`i`$, with no same-color completions. Thus the mask between $`i`$ and each random row in the link of $`v`$ is the same two-element set. The homogeneous-pattern check in Section 2 gives just two possibilities.

* In pattern $`M_t`$ the vertex has ordinary labels to the two different colors of $`i`$.
* In pattern $`N_t`$ the vertex has forward arrows with both of those positions. Say it is **attached** to $`i`$ in this case.

For this paragraph only, regard each member of $`i`$ as attached to $`i`$ too. Indeed its two labels inside the row are the corresponding forward arrows by goodness. For two good rows $`i,j`$, if a vertex of $`i`$ is attached to $`j`$, the two different colors in $`j`$ are attached back to $`i`$. This follows from the arrows just described, including the case of a shared vertex. Repeating the implication reaches all six positions since the bipartite graph joining unlike colors on the two rows is connected. Any vertex outside these rows attached to one must now be attached to both. Otherwise take it as the start of a forward path to a vertex of the first row and then one of the second in the three successive colors. The end pair would be ordinary. It follows that the two vertices in each common color position have identical labels to all other colors, so they must coincide. Thus the rows were identical.

We have proved that distinct good rows are disjoint and all their different-color cross pairs are ordinary. No vertex outside the good rows can be attached to two of them. Otherwise a path from a position of the first row through that vertex to a position of the second in successive colors would again have an ordinary end pair. In particular **both ends of every reverse pair are outside all good rows**.

## 5. Summing the row derivatives

For a good row $`i`$, keep the color of its entries and attached vertices fixed and shift every other color forward by one. Write $`C_i(v,w)`$ for the actual number of completions of the pair $`v,w`$ in this row and $`B_i(v,w)`$ for the indicator that the shifted colors differ. We use three final restrictions.

1. For an outside vertex the only possible internal pair it completes in $`i`$ is the pair omitting its shifted color. Hence $`C_i\le B_i`$ for every pair meeting $`i`$.
2. For pairs outside $`i`$, $`C_i\le B_i`$ unless the pair is reverse and at least one endpoint is attached to $`i`$.
3. For a reverse pair with neither endpoint attached to $`i`$, if its labeling position in $`i`$ actually completes it, then **neither endpoint completes an internal pair** in $`i`$.

These are the [completion tests](diffuse.py). For the first, use two more random rows as in Section 4. For the last two use those same rows for both vertices, requiring also the labels of the pair to be realized on the two random rows. These finitely many conditions hold together with probability tending to one. On the three old rows the links of the outside vertices between rows are therefore prescribed. In testing a proposed set of completions in $`i`$, all internal link edges can be deleted except any required by the particular test. After fixing the first color the checker tries the three second colors, both attachment choices for each vertex, the possible pair labels and all eight subsets of positions in $`i`$. For the third restriction it adds the internal pair specified by restriction 1 at either endpoint in turn. All exclusions use just the three forbidden configurations.

Let $`W`$ be the set of endpoints of reverse pairs and $`T=\sum_{v\in W}x_v`$. Since good rows have total probability $`1-o(1)`$, Section 4 and the marginal approximation give $`T=o(1)`$.

For each $`v\in W`$, choose one reverse partner. On good rows of total probability $`1-o(1)`$ the pair is completed at its labeling position and neither vertex is attached. Here the mass of the at most two attachment rows is negligible by diffuseness. On all these rows $`v`$ misses its internal pair. Therefore in the sum of $`C_i-B_i`$ weighted by pair products, the two pairs of $`v`$ with the two row entries of different shifted colors cost together $`x_v`$ times the sum of those two entries' weights. Summing this loss over the indicated rows gives at least $`(2-o(1))x_v`$. Indeed the good rows are disjoint and the sum over their entries of the discrepancies between the actual weights and their individual row parameters is $`o(1)`$, by the marginal approximation and the negligible total probability of bad rows. These charged pairs do not overlap for different vertices of $`W`$.

Each reverse pair can produce a positive discrepancy in at most two rows by Section 4, and $`C_i\le3`$ in any row. No other pair can contribute a positive discrepancy. Thus with sums over good rows and unordered vertex pairs,

```math
\sum_i\sum_{v\lt w}(C_i(v,w)-B_i(v,w))x_vx_w
\le 6\sum_{\{v,w\}\ \mathrm{reverse}}x_vx_w-(2-o(1))T
\le 3T^2-(2-o(1))T\le0 .
```

Yet on every good row the sum with $`C_i`$ equals the three derivatives, hence $`3L(G)>3`$. The sum with $`B_i`$ is $`XY+YZ+ZX\le3`$ for the shifted color totals. There is at least one good row. This is the required contradiction. $`\square`$

## Scope and reproducibility

Run `python3 -I -B diffuse.py` in this directory, in addition to the checks linked from [the local theorem](README.md) and [the two-row bound](two.md). Only the finite restrictions specified in the proof are computer-assisted. The probabilistic and polynomial arguments are by hand. No independent review, refereeing or Lean verification is claimed.

The result concerns vertex-minimal witnesses and distributions passing the stated row test with high probability. It does not yet give a gap for graphs failing the test, even some whose ordinary rainbow density is close to the tripartite value. The repeated-row edges are essential to the test. The [Erdős question](https://users.renyi.hu/~p_erdos/1979-17.pdf#page=6) remains open.
