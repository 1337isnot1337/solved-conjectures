# Unbounded additive gaps from the Moore bounds at fixed degree

[Overview](README.md) · [Tree lemma](TREES.md) · [Polynomial lemma](POLYNOMIALS.md) · [Sources and checks](REVIEW.md)

**Theorem.** Fix an integer $`d\ge3`$ and put $`z=d-1`$,
```math
T_h=1+z+\cdots+z^{h-1},\qquad M_h=1+d T_h.
```
In each of the following four problems on finite simple graphs, the specified quantity tends to positive infinity, uniformly over the graphs as $`h\to\infty`$. Write $`n`$ for the number of vertices.

| Hypotheses | Quantity |
| --- | --- |
| Minimum degree at least $`d`$, girth at least $`2h+1`$ | $`n-M_h`$ |
| Minimum degree at least $`d`$, girth at least $`2h`$ | $`n-2T_h`$ |
| Maximum degree at most $`d`$, diameter at most $`h`$ | $`M_h-n`$ |
| Bipartite, maximum degree at most $`d`$, diameter at most $`h`$ | $`2T_h-n`$ |

In particular [Eze and Jajcay's BB3](https://ejgta.org/index.php/ejgta/article/download/2325/pdf_352#page=4) has a negative answer. For **every** fixed degree, bounded excess is impossible even on an infinite subsequence of girths. The degree–diameter statements give the corresponding additive divergence with the degree fixed.

## Proof strategy

Assume a bounded gap. The graph is regular and a matrix of nonnegative integers records the gap. It has bounded row sums and commutes with adjacency. Apart from a bounded number of exceptions the adjacency eigenvalues form exponentially narrow clusters with unequal masses.

An integer product of eigenvalue differences would be too small if large multiplicities were absent. To analyze those multiplicities, the [tree lemma](TREES.md) gives a polynomial matrix model for the limiting law of the error matrix at each adjacency parameter. The [polynomial lemma](POLYNOMIALS.md) shows that every atom of this law, almost everywhere, lies on a fixed algebraic branch with constant conditional mass. The actual integer matrices must then realize this relation exactly on almost all the corresponding mass. The error polynomial is so steep that there can only be one such eigenvalue per branch in a cluster. Its multiplicity would track the varying mass of that cluster. Arithmetic conjugacy rules this out.

We give the argument along any sequence with the stated gap bounded above. Passing to subsequences will always be allowed.

## 1. Walk counts and the error matrix

With $`A`$ the adjacency matrix, use the polynomials
```math
P_0=1,\qquad P_1=X,\qquad P_j=XP_{j-1}-zP_{j-2}\quad(j\ge2).
```
On a $`d`$-regular graph, $`P_j(A)`$ counts nonbacktracking walks of lengths $`j,j-2,\ldots`$ down to zero or one. Indeed subtracting $`P_{j-2}`$ gives the length-$`j`$ polynomial $`W_j`$ of the tree lemma. In the walk recurrence one subtracts the $`z`$ continuations per shorter walk that immediately reverse at the last step, with $`d`$ for the exceptional length two. The row sum $`P_j(d)`$ equals $`T_{j+1}`$ by the recurrence. Let $`J`$ be the all-ones matrix.

Write $`e`$ for the gap in the theorem. We verify $`e\ge0`$, regularity and connectedness for large $`h`$, girth tending to infinity and the following description of a symmetric nonnegative integral matrix $`E`$ with bounded row sums. All constants may depend on $`d`$ and the assumed gap bound.

**Odd girth bound.** The nonbacktracking walks of lengths zero through $`h`$ from a vertex have distinct endpoints, since a repetition would give a cycle of length at most $`2h`$. Their number is at least $`M_h`$, with at least $`z^{h-1}`$ additional endpoints when the initial vertex has degree above $`d`$. Thus the graph is regular for large $`h`$. Each component alone has at least $`M_h`$ vertices, so there is only one. Take
```math
E=J-P_h(A)-P_{h-1}(A).
```
It has row sum $`e`$.

**Even girth bound.** Grow trees away from the two ends of an edge, excluding that edge, to depth $`h-1`$. A collision gives a cycle of length at most $`2h-1`$. We get at least $`2T_h`$ vertices and an extra $`z^{h-2}`$ or more if an endpoint has degree above $`d`$. Again we have regularity and connectedness. The zero-one matrix $`P_{h-1}(A)`$ has disjoint row supports at adjacent vertices. An intersection would give an odd closed walk of length at most $`2h-1`$. Hence for each edge the two corresponding entries in any column sum to at most one. Summing at a vertex gives
```math
E=dJ-(dI+A)P_{h-1}(A)\ge0
```
entrywise, with row sum $`de`$. This is the even-girth error matrix of [the BB2 argument](https://github.com/1337isnot1337/solved-conjectures/blob/610a08b3eebb841399e52297ce2e91b4951894d1/research/bermond-bollobas-cages/PROOF.md).

**Diameter bound.** Walks of lengths at most $`h`$ from any starting vertex cover all vertices. There are at most $`M_h`$ nonbacktracking walks, with a loss of at least $`z^{h-1}`$ at a deficient starting vertex. Thus we have regularity. Here
```math
E=P_h(A)+P_{h-1}(A)-J
```
is nonnegative with row sum $`e`$.

**Bipartite diameter bound.** From any start use lengths $`h-1,h-3,\ldots`$. These walks cover the entire part of that parity, because the diameter is at most $`h`$. Each part has size at most $`T_h`$. Losing a neighbor at any start costs at least $`z^{h-2}`$ walks, so again we have regularity. The two parts are now equal by edge counting. Let $`J_*`$ be one on pairs in the same part if $`h-1`$ is even, on pairs in opposite parts otherwise, and zero elsewhere. Now
```math
E=P_{h-1}(A)-J_*
```
is nonnegative with row sum $`e/2`$.

In both diameter cases there is no cycle of length at most $`h`$ for large $`h`$. Otherwise follow the two arcs from one cycle vertex to another as near antipodal as possible. Append a common nonbacktracking suffix beginning on an edge off the cycle so that the longer walk has length $`h`$, or $`h-1`$ in the bipartite case when the arcs have equal lengths. The suffix has length at least $`h/2-1`$ and the number of choices grows at least as $`(d-2)z^{h/2-2}`$. This gives disjoint pairs of walks with identical endpoints. A fiber of $`a`$ walks contributes $`a-1`$ redundant walks if nonempty, at least its number of disjoint pairs. This contradicts the bounded row surplus.

The matrices $`E`$ commute with $`A`$ and are scalar on each adjacency eigenspace. Indeed $`J`$ acts on the constants and $`J_*`$ acts on the span of the two part indicators, corresponding to $`d,-d`$. For a nontrivial adjacency eigenvalue $`x`$ (omitting $`d`$ and, in the bipartite diameter case, $`-d`$) its paired error eigenvalue has the form
```math
y=q_h(x)=a(x)F_s(x),\qquad F_s=P_s+bP_{s-1}.
```
In the four cases in order the triples $`(s,b,a)`$ are
```math
(h,1,-1),\quad(h-1,0,-(d+X)),\quad(h,1,1),\quad(h-1,0,1).
```
All error eigenvalues are bounded in absolute value by a common row-sum bound $`M\ge1`$.

We will need one more uniform bound. For $`0\le j\le s-1`$ the entries of $`P_j(A)`$ are bounded by a constant independent of $`h,j`$. In the girth cases they are zero or one. In the ordinary diameter case the full walk count is bounded by $`1+e`$. In the bipartite diameter case the chosen parity counts are bounded by $`1+e/2`$. For the other parity one can append an edge to every walk, or use $`P_j(A)\le A P_{j+1}(A)`$ entrywise from the recurrence and $`z\ge1`$.

## 2. Cluster locations

On writing $`x(\theta)=2\sqrt z\cos\theta`$, we have
```math
z^{-j/2}P_j(x(\theta))=u_j(\theta)
=\frac{\sin((j+1)\theta)}{\sin\theta}.
```
Put $`\phi(\theta)=\arg(1+b z^{-1/2}e^{-i\theta})`$, taking the continuous argument with endpoints zero. The argument and its derivatives are bounded since $`z\ge2`$. The numerator of $`z^{-s/2} F_s(x(\theta))`$, over the denominator $`\sin\theta`$, is
```math
|1+b z^{-1/2}e^{-i\theta}|\sin((s+1)\theta+\phi(\theta)).
```
The phase increases strictly for large $`s`$. The $`s`$ roots $`x_i=x(\theta_i)`$ correspond to phase $`i\pi`$, $`1\le i\le s`$. The angles form an asymptotically uniform mesh with spacings comparable to $`1/h`$, including the endpoint gaps.

First dispose of the eigenvalues with $`|x|\ge2\sqrt z`$. Here $`|P_s(x)|\ge(s+1)z^{s/2}`$ and $`|P_{s-1}(x)|\le |P_s(x)|/\sqrt z`$, by the hyperbolic sine formula or the recurrence. Thus $`|q_h(x)|\le M`$ excludes all such nontrivial eigenvalues except possibly in the even girth case. There they must be within $`O(z^{-s/2}/s)`$ of $`-d`$, so $`|P_s(x)|=(1+o(1))T_h`$. For the last estimate use parity and
```math
P_s(t)=\frac{v_+^{s+1}-v_-^{s+1}}{v_+-v_-},
\qquad v_\pm=\frac{t\pm\sqrt{t^2-4z}}2.
```
At $`t=d`$ the two values are $`z,1`$, distinct and positive, so the tiny change of $`t`$ gives relative error $`o(1)`$ even after taking the powers. Since $`P_s(A)`$ in that case is symmetric zero-one with constant row sum $`T_h`$, the trace of its square is $`nT_h`$. There are only $`O(1)`$ exceptional eigenvalues counting multiplicities.

On the remaining interval the factor $`a`$ is bounded away from zero. The phase formula and boundedness of $`q_h`$ now give
```math
|\theta-\theta_i|\le C z^{-s/2}/h
```
for some $`i`$. Indeed the phase is within $`O(z^{-s/2}\sin\theta)`$ of an integer multiple of $`\pi`$. Neither endpoint multiple works, by the lower bound on the phase derivative. Call these disjoint intervals the clusters. On any fixed compact subinterval of $`(0,\pi)`$, throughout each such cluster, the derivative of $`q_h(x)`$ in $`x`$ has constant sign and absolute value at least $`c h z^{s/2}`$, for some $`c>0`$. In the derivative the cosine of the phase tends uniformly in absolute value to one and all terms multiplying its sine have bounded coefficients after removing $`z^{s/2}`$.

## 3. The joint law in each individual cluster

The ordinary eigenvalue law tends to the tree law $`\rho`$ by counting walks of any fixed length, using girth tending to infinity. In angular coordinates the measure is
```math
d\rho=g(\theta)\frac{d\theta}{\pi},\qquad
g(\theta)=\frac{2d z\sin^2\theta}{(z-1)^2+4z\sin^2\theta}.
```
Indeed $`\int P_j\,d\rho`$ equals one for even $`j`$ and zero for odd $`j`$ from the closed walks on the tree. These moments characterize the measure on a compact interval and agree with the expression above by orthogonality of the sines and
```math
g(\theta)=2\sin\theta\sum_{l\ge0}z^{-l}\sin((2l+1)\theta).
```

Apply the [tree lemma](TREES.md) to $`A,E`$. Write $`p_k(t)`$ for the limiting conditional moments and $`\nu_t`$ for their compactly supported probability measure supplied by the polynomial model. Thus for fixed $`j,k`$,
```math
\frac1n\mathop{\mathrm{tr}} P_j(A)E^k
\longrightarrow \int P_j(t)p_k(t)\,d\rho(t).
```
In particular the joint empirical law of the paired eigenvalues tends to $`\rho(dt)\nu_t(dy)`$. Pairings count multiplicity throughout. We need a stronger conclusion. With $`i`$ ranging over the clusters, define finite measures
```math
\mu_{h,i}=\frac hn \sum_{x\text{ in cluster }i}\delta_{q_h(x)}.
```
For every continuous test function $`f`$ on a common compact interval containing the error spectra and the model spectra,
```math
\int f\,d\mu_{h,i}
=g(\theta_i)\int f\,d\nu_{x_i}+o(1)
\qquad\text{uniformly in }i. \tag{1}
```

**Interpolation.** Define
```math
D_i=\sum_{j=0}^{s-1}u_j(\theta_i)^2,\qquad
L_i(t)=D_i^{-1}\sum_{j=0}^{s-1}u_j(\theta_i)z^{-j/2}P_j(t).
```
The vectors with coordinates $`u_j(\theta_i)`$ are eigenvectors at $`x_i`$ of the symmetric tridiagonal matrix with off-diagonals $`\sqrt z`$ and zero diagonal except for final entry $`-b`$, by the recurrence and the last boundary condition $`P_s+bP_{s-1}=0`$. Thus $`L_i(x_l)`$ is one for $`l=i`$ and zero otherwise. Also
```math
D_i\sin^2\theta_i
=\frac{s}{2}-\frac{\sin(s\theta_i)\cos((s+1)\theta_i)}{2\sin\theta_i}
=\frac h2+O(1)
```
uniformly. In the second step use $`s\theta_i=i\pi-\theta_i-\phi(\theta_i)`$ and $`|\phi(\theta)|\le C\sin\theta`$.

For each fixed $`k`$,
```math
\int y^k\,d\mu_{h,i}=\frac hn\mathop{\mathrm{tr}} L_i(A)E^k+o(1)
```
uniformly. Indeed $`u_j`$ is a sum of $`j+1`$ complex exponentials with frequencies bounded by $`j`$, so the angular derivative of $`L_i(x(\theta))`$ is polynomially bounded in $`h`$. The exponential cluster widths absorb this and the factor $`h`$. On the exceptional eigenvalues, $`|P_j(x)|\le P_j(d)`$ by row sums, giving $`|L_i(x)|\le O(h^2 z^{s/2})`$, harmless since $`n`$ is of order $`z^h`$.

For $`j\le s-1`$, the normalized trace of $`P_j(A)E^k`$ is bounded by a constant depending on $`k`$, by the uniform entry bound of Section 1 and row sums of $`E^k`$. The terms of the interpolation sum after multiplication by $`h`$ are therefore bounded by a constant times $`(j+1)z^{-j/2}`$. Passing first through any fixed initial segment and then bounding the tail, the answer up to uniform $`o(1)`$ is
```math
2\sin^2\theta_i \sum_{j\ge0}u_j(\theta_i)
 \int z^{-j/2}P_j(t)p_k(t)\,d\rho(t)
= g(\theta_i)p_k(x_i).
```
For the equality, the $`u_j`$ are orthonormal for $`2\sin^2\theta\,d\theta/\pi`$ and span the polynomials in $`\cos\theta`$. The sum is the uniformly convergent orthogonal expansion of the continuous function $`g(\theta)p_k(x(\theta))/(2\sin^2\theta)`$ with removable endpoint values. This proves (1) for monomials. The case $`k=0`$ bounds all the masses, so polynomial approximation proves (1) as stated.

## 4. Algebraic branches are impossible

By the [polynomial lemma](POLYNOMIALS.md), for almost every $`t`$ the atoms of $`\nu_t`$ consist of the roots of fixed monic irreducible polynomials $`F(t,Y)`$. Each root belonging to the same factor has the same constant mass $`c_F`$. Suppose there is such a factor, of $`Y`$-degree $`r`$ with $`c_F=c>0`$.

**Exact incidence.** The proportion of paired eigenvalues on $`F(x,y)=0`$ tends to $`rc`$. In fact the limiting joint law gives this closed set mass $`rc`$, since $`\rho`$ is absolutely continuous in the interior and gives no mass to the endpoints. The product of the nonzero eigenvalues of the integer matrix $`F(A,E)`$ has absolute value at least one by its characteristic polynomial. As their absolute values are bounded by a constant $`C_F\ge1`$, the proportion in $`0<|F(x,y)|<\delta<1`$ is at most $`\log C_F/\log(1/\delta)`$. Weak convergence, first on the closed zero set for an upper bound and then on the open $`\delta`$-neighborhood in value for a lower bound, proves the assertion.

**One eigenvalue per root in each cluster.** Outside the finitely many zeros of the discriminant of $`F`$ and the endpoints, the $`r`$ real roots form locally differentiable functions of $`x`$ with bounded derivatives on compact subintervals. The derivative estimate of Section 2 implies that each cluster in such a subinterval contains at most one distinct adjacency eigenvalue on each branch, for large $`h`$.

To make the multiplicity conclusion precise, for every node use the ordered roots of $`F(x_i,Y)`$, counting repetitions. Assign the exact incidences in cluster $`i`$ to their ordered branch at the actual adjacency value, breaking ties arbitrarily. Let $`a_{i,l}`$ be their number with multiplicity, multiplied by $`h/n`$, for $`1\le l\le r`$. We claim
```math
\frac1h\sum_{i=1}^s\sum_{l=1}^r |a_{i,l}-c g(\theta_i)|\longrightarrow0. \tag{2}
```
For almost every $`\theta\in(0,\pi)`$, take the node whose index corresponds to the equal mesh cell $`((i-1)\pi/s,i\pi/s]`$ containing $`\theta`$. Then $`\theta_i\to\theta`$. By (1) and weak continuity, the cluster measures converge weakly to $`g(\theta)\nu_{x(\theta)}`$. The $`l`$-th root is simple at this limit and is an atom of mass exactly $`c`$ in the conditional law. The limsup of $`a_{i,l}`$ is at most $`cg(\theta)`$, by using successively smaller closed neighborhoods of that root. The positive parts of the discrepancies therefore have vanishing average by bounded convergence, since $`s/h\to1`$. The signed average tends to zero by exact incidence, $`\int g(\theta)\,d\theta/\pi=1`$ and the negligible outliers. This proves (2).

Choose a paired eigenvalue uniformly with multiplicity among the exact incidences. Write $`m(x)`$ for its full adjacency multiplicity. Off the exceptional nodes there is at most one distinct eigenvalue per branch in the cluster, and $`E`$ is scalar on each adjacency eigenspace. Hence (2) gives, in probability,
```math
\frac h n m(x)-c G(x)\longrightarrow 0,\qquad
G(x)=\frac{d(4z-x^2)}{2(d^2-x^2)}. \tag{3}
```
Here $`G(x(\theta))=g(\theta)`$. The exceptional values $`\pm d`$ can be assigned any finite value in (3). For detail, discard small fixed neighborhoods of the endpoints and the finitely many discriminant zeros. Their total mass can be made arbitrarily small by (1). On what remains, each branch weight is bounded and the fraction of cells with a discrepancy above any fixed threshold tends to zero. Replacing a node by its cluster member changes $`G`$ by $`o(1)`$ there.

**Conjugacy.** All the conjugates over $`\mathbb Q`$ of an adjacency eigenvalue occur with equal multiplicities, since its characteristic polynomial has integer coefficients. They also stay in the exact incidence set. Away from the exceptional rational values $`\pm d`$ this follows from the integer polynomial identity $`y=q_h(x)`$. For $`\pm d`$ the adjacency conjugacy class is a singleton. Choose $`x'`$ uniformly among the conjugates of $`x`$, independently within its class, allowing $`x'=x`$. It has the same marginal law. Applying (3) twice gives $`G(x)-G(x')\to0`$ in probability. Since $`G`$ is a strictly decreasing continuous function of $`x^2`$ on $`[0,4z]`$ in that variable, we get
```math
x^2-(x')^2\longrightarrow0\quad\text{in probability}.
```

This is impossible. Within each conjugacy class the squares, with repetitions, are the roots of a monic integer polynomial, by taking the product of $`Y-x^2`$ over that class. The product of all nonzero ordered pair differences of these roots is a nonzero integer. It is invariant under conjugacy and is an algebraic integer. Hence the conditional mean of $`\log|x^2-(x')^2|`$, with equal-square pairs assigned value zero, is nonnegative. The positive part is at most $`\log(d^2)`$. Thus for $`0<\delta<1`$ the probability of a nonzero difference of magnitude below $`\delta`$ is at most $`\log(d^2)/\log(1/\delta)`$, also after averaging over classes. The difference must be **exactly zero** with probability tending to one. In any class with more than one distinct square the equal-square probability is at most one half, since each distinct square occurs equally often. So almost all the selected mass must have a single rational integer square. There are only finitely many in the allowed interval. The ordinary limiting law $`\rho`$ has no atoms, whereas the selected mass has limiting proportion $`rc>0`$. This contradiction proves that $`\nu_t`$ is nonatomic for almost every $`t`$.

## 5. The final integer product

Write $`w_i=\mu_{h,i}(\mathbb R)/h`$ for the fraction of all eigenvalues in cluster $`i`$. We have
```math
h\sum_i w_i^2\longrightarrow
\int_0^\pi g(\theta)^2\frac{d\theta}{\pi}>1,
\qquad
h\sum_{x\ \mathrm{distinct}}(m(x)/n)^2\longrightarrow0. \tag{4}
```
The first assertion follows from (1) and the fact that $`g`$ is nonconstant with mean one. For the second, in the mesh cells of Section 4 the cluster measures tend weakly for almost every angle to a nonatomic measure. On a compact interval the largest atom then tends to zero, by taking a convergent subsequence of its locations if necessary. An individual adjacency multiplicity scaled by $`h/n`$ is bounded by that largest atom. Thus the contribution to the second sum after multiplication by $`h`$ is at most the average with factor $`1/h`$ of the largest cluster atoms times the corresponding bounded cluster masses. This tends to zero by bounded convergence. The $`O(1)`$ outliers are negligible.

Now take the product of all nonzero ordered pair differences of the adjacency eigenvalues, counting multiplicity. It has absolute value at least one by the same algebraic-integer argument. Its log divided by $`n^2`$ is nonnegative. For **distinct** members of the same cluster the logarithm is at most
```math
-\tfrac12 h\log z+O(1).
```
Their ordered pair proportion is $`\sum_i w_i^2`$ minus the contribution from equal eigenvalues within clusters. By (4) the limsup of this part of the normalized log is at most $`-\tfrac12\log z\int g^2\,d\theta/\pi`$.

For the remaining pairs an upper bound on the limsup is
```math
\iint\log|x-x'|\,d\rho(x)d\rho(x')\le \tfrac12\log z.
```
Indeed truncate the log from below at a fixed $`-B`$. The omitted pairs, including the zero differences, have proportion tending to zero. Weak convergence applies to the bounded continuous kernel and then we let $`B`$ grow. For the energy inequality write $`x=x(\theta),x'=x(\psi)`$. The logarithm equals
```math
\tfrac12\log z+
\log|1-e^{i(\theta-\psi)}|+\log|1-e^{i(\theta+\psi)}|.
```
With each exponential multiplied by $`0<r<1`$, the sum of the last two terms integrates to
```math
-2\sum_{k\ge1}\frac{r^k}{k}
 \left(\int_0^\pi\cos(k\theta)g(\theta)\frac{d\theta}{\pi}\right)^2\le0.
```
As $`r\uparrow1`$ the logarithms converge in mean square on the circle by the square summability of their Fourier coefficients, hence also in this integral since $`g`$ is bounded.

The total limsup is therefore strictly negative. This contradicts the integer product, completing all four cases.
