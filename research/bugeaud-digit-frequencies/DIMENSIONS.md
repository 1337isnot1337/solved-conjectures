# A joint dimension law for digit counts and bad approximation

OpenAI Codex and Cinna Davis · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3257)

How does the answer to [Bugeaud’s Problem 10.41](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=238) change if the constants in both restrictions are specified? We show that the two costs add to first order. Bad approximation contributes the same coefficient for every nonconstant digit distribution. Confinement of the count errors contributes a Dirichlet eigenvalue depending on that distribution.

## 1. Results

Fix an integer $`b\ge2`$. Let $`B(c)`$ consist of the irrationals $`x\in[0,1)`$ with $`q|qx-a|\ge c`$ for all integers $`a`$ and $`q\ge1`$. We allow $`c=0`$. For a probability vector $`p`$ on digits, write $`F(p)`$ for the set with limiting digit frequencies $`p`$, and $`F_C(p)`$ for the subset on which every digit count in every prefix of length $`n`$ differs from $`np_i`$ by at most $`C`$ for the corresponding digit $`i`$. Write $`H(p)=-\sum_{p_i>0}p_i\log p_i`$.

**Theorem 3.** Suppose at least two coordinates of $`p`$ are positive. For each fixed $`\kappa\ge0`$,

```math
 \dim_H\big(F_C(p)\cap B(\kappa/C^2)\big)
 =\frac{H(p)}{\log b}
 -\left(\frac{\lambda(p)}{\log b}+\frac{6\kappa}{\pi^2}\right)C^{-2}
 +o(C^{-2})\qquad(C\to\infty). \tag{10}
```

The number $`\lambda(p)`$ is the first Dirichlet eigenvalue for Brownian motion of covariance $`\mathop{\mathrm{diag}}(p)-pp^\top`$ on the sum-zero subspace of the positive coordinates, killed on leaving the open unit cube in maximum norm. We take the positive eigenvalue of the negative generator, so that ordinary Brownian motion on $`(-1,1)`$ gives $`\pi^2/8`$. With exactly two positive frequencies $`a,1-a`$ one has $`\lambda(p)=\pi^2 a(1-a)/8`$ by projecting to the first coordinate.

For limiting frequencies alone we obtain

```math
 \dim_H\big(F(p)\cap B(c)\big)
 =\frac{H(p)}{\log b}-\frac{6c}{\pi^2}+o(c)
 \qquad(c\downarrow0). \tag{11}
```

The formulas are unchanged if digits of zero weight are prohibited completely. In (11) allowing them includes expansions where they occur infinitely often.

**Theorem 4.** Both statements extend to overlapping words of any fixed length $`m\ge1`$ with the following hypotheses and conventions.

* A word $`e`$ of length $`m`$ is an edge from its prefix of length $`m-1`$ to its suffix of length $`m-1`$. For $`m=1`$ there is a single vertex, the empty word. For $`m>1`$, $`n`$ counts the first $`n`$ starting positions, so that $`n+m-1`$ digits have been read. Using all words contained in the first $`n`$ digits changes the count errors by at most $`m-1`$, which does not change either formula.
* Let $`p=(p_e)`$ have sum one, with nonnegative entries and equal total incoming and outgoing weight at each vertex. The graph of its positive edges $`E`$ and their endpoints must be strongly connected. For each of its vertices $`v`$ let $`p_v`$ be its outgoing weight and write $`P_e=p_e/p_v`$ for the transition probability of $`e`$ leaving $`v`$. Replace $`H(p)`$ by the entropy rate $`h=-\sum_{e\in E}p_e\log P_e`$, assumed positive.
* Use the covariance and subspace in section 2 below to define $`\lambda(p)`$. Words of zero weight may be allowed in the counts or forbidden from the start. We make no assertion in Theorem 4 about disconnected positive supports or zero entropy.

We prove Theorem 4, which specializes to Theorem 3. Though the dimension involves a limit over arbitrarily long strings, the calculation will use a uniform one-block estimate with every starting state and offset allowed in the upper bound.

## 2. The count process

Let $`Z_j`$ denote the edge taken at step $`j`$ by the finite Markov chain with transitions $`P_e`$. Write $`\mathbf e_e`$ for the unit coordinate vector of that edge in $`\mathbb R^E`$. The centered count process is

```math
 S_n=\sum_{j=1}^n(\mathbf e_{Z_j}-p).
```

Here and below vectors on $`E`$ omit zero-weight coordinates. Let $`V`$ consist of the vectors on $`E`$ having sum zero and equal incoming and outgoing sums at each vertex. The distance of $`S_n`$ from $`V`$ is bounded independently of $`n`$. Its total is zero and the outgoing minus incoming sums are the differences of the initial and terminal vertex indicators, a finite list of possibilities.

Starting at a fixed vertex $`o`$ let $`\tau`$ be the first positive return time and define

```math
 \Sigma=\frac{\mathbb E_o[S_\tau S_\tau^\top]}{\mathbb E_o\tau}.
```

The first return and the first arrival from any state have exponential tails. From every state there is a path of uniformly bounded length and uniformly positive probability to $`o`$, using a positive-length return from $`o`$. The normalized expected edge counts per excursion are $`p`$. Indeed, the counts balance in expectation, and their outgoing proportions follow $`P_e`$, so the vertex law is stationary and hence equals $`(p_v)`$. In particular $`\mathbb E_o S_\tau=0`$.

The covariance is supported on $`V`$ and positive definite there. If a linear functional $`z`$ has zero variance, the edge weights $`z_e-\sum_{f\in E}p_fz_f`$ sum to zero on each possible return excursion and hence on every closed walk from $`o`$. By appending a path back to $`o`$, path sums from $`o`$ to any vertex are independent of the path. Thus the weights are differences of a vertex potential, and $`z`$ annihilates $`V`$. Positive entropy implies that some vertex has more than one outgoing edge. There are then more edges than vertices, so $`V`$ has positive dimension. For $`m=1`$ one has $`\tau=1`$ and obtains exactly the covariance and subspace in Theorem 3.

For every fixed $`T>0`$ the linearly interpolated paths

```math
 t\longmapsto C^{-1}S_{\lfloor C^2t\rfloor},\qquad 0\le t\le T,
```

where interpolation is between the indicated mesh values, converge in law in the uniform topology to Brownian motion $`W`$ with covariance $`\Sigma`$ per unit time. This holds for every initial state. Indeed the return excursions give independent identically distributed centered rewards. Apply [Donsker’s theorem](https://www.math.utah.edu/~davar/ps-pdf-files/donsker.pdf#page=3) to them. The vector version follows from coordinate tightness and the multivariate central limit theorem for increments on disjoint intervals. The number of excursions up to time $`C^2t`$ divided by $`C^2`$ tends uniformly to $`t/\mathbb E_o\tau`$ by the strong law and monotonicity. This time change needs no independence because its limit is deterministic. The initial and unfinished pieces are negligible since even the maximum of $`O(C^2)`$ excursion lengths is $`o(C)`$ in probability. This also shows that the covariance formula is independent of the choice of $`o`$.

## 3. The probability of confinement

Put $`\Omega=\{w\in V:\|w\|_\infty\lt1\}`$ and let $`K_t`$ be the Brownian transition operator killed on exiting $`\Omega`$. Define $`\lambda=\lambda(p)=-\log\|K_1\|_{2\to2}`$ on Lebesgue measure on $`V`$ restricted to $`\Omega`$. This agrees with the first Dirichlet eigenvalue described above, by a linear change of coordinates and the [Dirichlet heat semigroup](https://hopf.math.purdue.edu/~banuelos/Papers/msrilec.pdf#page=20). We only need the following elementary bounds, for integers $`T\ge2`$ and constants $`a,A>0`$ independent of $`T`$.

```math
 \begin{aligned}
 \sup_{z\in\mathbb R^E}
 \Pr\{\|z+W_t\|_\infty\le1\text{ for }0\le t\le T\}
 &\le A e^{-\lambda T},
 \\ \inf_{z\in V,\ \|z\|_\infty\le1/2}
 \Pr\{z+W_t\in\Omega\text{ for }0\le t\le T,\quad
       z+W_T\in\tfrac12\Omega\}
 &\ge a e^{-\lambda T}.
 \end{aligned} \tag{12}
```

For the first bound centering maximizes the probability even when the offset is outside $`V`$. At any finite grid of positive times use the joint centered Gaussian density on a product of copies of $`V`$. Each of its superlevel sets is a symmetric ellipsoid. Intersect the ellipsoid with the translated count constraints. The midpoint set of this intersection and its negative lies inside the centered intersection, so the Brunn–Minkowski inequality shows that its centered volume is at least the translated volume. Integration over levels, then a dense increasing sequence of time grids, gives the comparison. At the center the closed cube gives the same probability as the open cube by the reflection principle in each nonconstant coordinate. The other coordinates stay zero.

For completeness, the killed transition at time one has a bounded symmetric nonnegative kernel, bounded below by a positive constant on $`\tfrac12\overline{\Omega}\times\tfrac12\overline{\Omega}`$. The free Gaussian density is bounded there from below, and the Brownian bridge about the chord has positive probability to remain within maximum distance $`1/4`$ of it. The same description gives symmetry by path reversal. The resulting operator is compact and positive semidefinite since $`K_1=K_{1/2}^2`$. Its norm $`r_0`$ lies in $`(0,1)`$, using the uniform positive chance of a displacement greater than two for the upper bound. There is a nonnegative eigenfunction at $`r_0`$ by the variational principle and the nonnegative kernel. It has positive integral on $`\tfrac12\Omega`$ since the kernel is positive throughout the interior, again by the bridge argument.

The first probability from zero is bounded by a constant times $`r_0^{T-1}`$, using the bounded kernel for the first step and the operator norm thereafter. For the second, the first step gives a uniform positive density on $`\tfrac12\Omega`$. With $`f`$ its indicator, the probability is at least a positive constant times $`\langle f,K_1^{T-1}f\rangle`$, bounded below by a positive constant times $`r_0^{T-1}`$ by projection on the top eigenfunction. This proves (12).

## 4. Digit laws and rational exclusions

We apply the [block estimate (3)](https://github.com/1337isnot1337/solved-conjectures/blob/700f1678166ff366a0934e76d13080c47d60524b/research/bugeaud-digit-frequencies/LAW.md) with $`d=1`$. Depth $`N`$ means that the first $`m-1+N`$ digits have been specified, and the state is the suffix of length $`m-1`$. The conditional law of the remaining digits given the state $`v`$ is the Markov law described in section 2. We may start this law after any finite prefix ending at a supported state. The point has the form

```math
 x=a+b^{-N}b^{-(m-1)}y,\qquad y\sim\nu_v,
```

where $`a`$ is the prefix value with zero continuation and $`\nu_v`$ is the distribution of the number coded by the remaining digits starting at $`v`$. This gives (1) of the block estimate at all subsequent depths.

Here are the other hypotheses of that estimate.

* Uniformly in the starting state every path of length $`k`$ has probability $`O(\sigma^k)`$ for some $`\sigma\in(0,1)`$. Indeed a path that avoids all branching vertices for more steps than the number of vertices would find a deterministic closed cycle. Strong connectivity and positive entropy preclude that. Each passage through a branching vertex costs a factor uniformly below one. Given the state, the successive new digits determine the edges uniquely. Thus an interval of length $`b^{-k}`$, meeting at most three closed cylinders in the ambient digit grid, has mass $`O(\sigma^k)`$. This proves (2) there for some $`0\lt\gamma\le1`$ and proves absence of atoms.
* At the first positive return to $`v`$, the return word of length $`k`$ acts on a fresh tail by $`y\mapsto a'+b^{-k}y`$, where $`a'`$ is its digit value. These similarities with the probabilities of the return words have $`\nu_v`$ as a stationary measure by the Markov property. The exponential tail of the return time gives the finite exponential moment, including the inverse ratios to a small positive power. There is no common fixed point, since iterating contractions with that point would force the stationary law to be a point mass. Thus [Bénard, He and Zhang, Theorem 1.2](https://arxiv.org/pdf/2508.09076v2#page=4) applies. The finite list of states gives uniform constants.

For an upper bound we need to allow all possible continuations after the last digit of a block. We spell out this detail because later blocks may contain zero-weight edges. Use the permissive core test in sections 3 and 4 of the block estimate with the **entire closed digit interval** of the short child. Delete it only when the same pair hits throughout that interval. A point with any continuation that survives the assigned inequalities still ensures acceptance. The proof of (6) there is unchanged. The diameter is at most $`b^{-(M+R)}`$, so an inner hit at a sampled point still forces the permissive deletion, and deletion still implies an outer hit there. The skipped steps concern the sampled law alone. For the long parent, an avoiding witness with arbitrary continuation also gives the required shortest-vector bound for all supported continuations by the same bounded shear. Thus (3) and its transition estimate apply with this enlarged interpretation of the upper test. No extension is needed for the lower test.

## 5. A coupling on the scale of the count errors

Fix $`\kappa>0`$ and an integer $`T\ge2`$. Take $`c=\kappa/C^2`$, and take $`R=\lceil c^{-\gamma/3}\rceil`$ as in the block estimate. Put

```math
 L=R\left\lceil\frac{TC^2}{R}\right\rceil .
```

Then $`R=o(C)`$, $`L/C^2\to T`$ and $`cL\to\kappa T`$. In (3) either conditional law $`Q_\pm`$ changes each transition of length $`R`$ by at most $`O(cR)`$ in total variation. We claim that under either law the centered counts of this block, starting from zero and rescaled by $`C`$ in space and by $`L/T`$ in time, still converge to $`W`$ on $`[0,T]`$. This assertion is uniform over all admissible starting prefixes.

Couple one path of the modified law with one ordinary Markov path started at the same state, one group of $`R`$ edges at a time. If the starting states of a group agree, maximally couple the entire next group. The chance of a mismatch is $`O(cR)`$. If the states differ, couple the terminal states first and then sample each group conditionally. There is probability bounded below to make the terminal states equal. In fact the states always belong to the same cyclic class at equal times. For an irreducible chain of period $`a`$, the $`a`$-step chain on each cyclic class is irreducible and aperiodic. For all sufficiently large multiples of $`a`$ its transition rows on that class have a common positive lower bound, by convergence to the stationary law there. The remaining fewer than $`a`$ steps cannot decrease the overlap of the endpoint laws. The modified law changes its endpoint distribution by only $`O(cR)`$. This proves the assertion, including for periodic chains.

If $`p_j`$ is the probability of unequal starting states at group $`j`$, then $`p_1=0`$ and $`p_{j+1}\le(1-\delta)p_j+O(cR)`$ for a fixed $`\delta>0`$. Thus the expected number of unequal groups, counting any change of any edge, is $`O((L/R)cR)=O(cL)`$. Each such group changes every partial count by at most $`R`$ in maximum norm. Consequently the expected maximum rescaled discrepancy between the two paths is $`O(cLR/C)=o(1)`$. This proves the claim by section 2. The argument allows the modified transition to depend on the entire past.

For any active count-error vector at the beginning of the block write $`z`$ for that vector divided by $`C`$. The following two consequences hold with constants independent of $`T`$ for all sufficiently large $`C`$ depending on $`T,\kappa`$. Write

```math
 \Lambda=\lambda+v_1\kappa\log b,\qquad v_1=6/\pi^2 .
```

1. **Upper.** Suppose $`\|z\|_\infty\le1`$ and there is a continuation of the prefix avoiding all earlier assigned hits. The original conditional mass of the blocks that obey the active count bound throughout and have a continuation avoiding the current assigned hits is at most $`2A e^{-\Lambda T}`$.
2. **Lower.** Suppose the path has used only positive edges, has avoided earlier assigned hits throughout its cylinder, and $`\|z\|_\infty\le1/2`$. The original conditional mass of the blocks obeying the count bound throughout, ending with rescaled error of norm at most $`1/2`$, and passing the strict event $`E_-`$ in (3), is at least $`(a/2)e^{-\Lambda T}`$. Here $`a,A`$ are from (12).

To see uniformity, take any sequence of starting prefixes and pass to a subsequence along which the bounded initial offsets converge. The preceding coupling gives the same Brownian limit for the increments. In the upper estimate use the closed path constraint and the first inequality of (12), even if the limiting offset is outside $`V`$. In the lower estimate the limiting offset belongs to $`V`$ by the bounded incidence error, since no forbidden edge has appeared. Use the open path condition with open terminal half cube and the second inequality of (12). These closed and open conditions give the respective bounds by weak convergence, since interpolation inside a convex cube preserves confinement. Finally apply (3) with the count event in place of $`A`$ there. Its prefactor tends to $`e^{-v_1\kappa T\log b}`$. For each fixed $`T`$ the error tends to zero, giving the displayed factors of two.

## 6. Dimension under the two constraints

Choose $`T`$ sufficiently large that $`p_+=2A e^{-\Lambda T}\lt1`$. Put $`p_-=(a/2)e^{-\Lambda T}`$. At fixed $`C`$ and $`L`$, probabilities of long admissible strings convert to their counts without a new cost at each block. For $`n`$ successive positive edges with total count vector $`np+O(C)`$, their path probability given the starting state satisfies

```math
 \prod_{e\in E}P_e^{N_e}=\exp(-nh+O_p(C)), \tag{13}
```

where $`N_e`$ denotes their counts. This uses the counts of the entire string.

For the lower bound start at any supported vertex and use only the lower choices of section 5, normalizing their original conditional probabilities at each long step. The initial error is zero. The assigned shells are consecutive and cover all positive denominators by primitive reduction, so the entire construction lies in $`B(c)`$. All count bounds hold, including the zero coordinates. The measure of any cylinder after $`j`$ long steps is at most

```math
 \exp(-jLh+O_p(C))p_-^{-j}.
```

There is a unique path for each digit string with the given initial vertex. The cylinders are grid intervals of length $`b^{-(m-1+jL)}`$. An interval of that size meets at most three such cylinders and the ratio between successive scales is fixed for fixed $`C`$. Mass distribution therefore gives the lower bound $`(h+L^{-1}\log p_-)/\log b`$.

For the upper bound any word of zero weight occurs at most $`C`$ times on the entire path. Use a countable union over finite prefixes after which all edges are positive. From each such prefix keep just the descendants with a continuation in the set under study. The upper estimate of section 5 bounds their total conditional mass at depth $`jL`$ beyond the prefix by $`p_+^j`$. The change in active count error on the whole suffix is at most $`2C`$, so (13) bounds the number of descendants by $`p_+^j\exp(jLh+O_p(C))`$. Using these as covers and taking the countable union gives the upper bound $`(h+L^{-1}\log p_+)/\log b`$.

Subtract $`h/\log b`$, multiply by $`C^2`$, and take lower and upper limits as $`C\to\infty`$. The two bounds are

```math
 \frac{-\Lambda+\log(a/2)/T}{\log b}
 \quad\text{and}\quad
 \frac{-\Lambda+\log(2A)/T}{\log b}.
```

Now let $`T\to\infty`$ to obtain (10). If $`\kappa=0`$, the same proof uses ordinary Markov paths with no deletion and $`L=\lceil TC^2\rceil`$. The lower measure gives zero mass to rational endpoints since its dimension bound is positive for large $`C`$. The formula follows also for this case. The result is unchanged when the count bound is shifted by any fixed amount, by monotonicity and squeezing the corresponding $`\kappa`$ between arbitrarily close fixed parameters in (10).

## 7. Limiting frequencies with no bound on count errors

For the lower estimate in (11), fix $`\kappa>0`$, put $`C=\sqrt{\kappa/c}`$ and use (10). It gives

```math
 \liminf_{c\downarrow0}
 \frac{\dim_H(F(p)\cap B(c))-h/\log b}{c}
 \ge -v_1-\frac{\lambda}{\kappa\log b}.
```

Let $`\kappa\to\infty`$. This construction uses no zero-weight words.

For the upper estimate we cannot discard a finite prefix and assume all remaining transitions are positive. Fix small $`c>0`$ first, with $`R`$ as in section 5, and take $`L=R\lceil1/(cR)\rceil`$. Split a prefix of $`n=jL`$ edges into $`j`$ blocks. Call a block exceptional if it contains a zero-weight edge. At a prefix with an actual continuation in $`B(c)`$, the sum of the Markov probabilities of nonexceptional next blocks still admitting such a continuation is at most

```math
 u=\exp(-v_1cL\log b)+O(c^\eta)\lt1
```

by (3) and section 4, using a uniform upper error. If the starting state is outside the graph there are no nonexceptional choices. For an exceptional block use weight one per choice and the trivial upper bound $`b^L`$ on the number of choices.

Fix a set of $`k`$ exceptional block indices and an initial word of length $`m-1`$. Multiply the indicated weights along paths with valid continuations. The total weight is at most $`u^{j-k}b^{Lk}`$ by successive summation over children. If the empirical frequencies of all words differ from $`p`$ by at most $`\epsilon`$ at time $`n`$, then $`k\le b^m\epsilon n`$. The weight of each of these prefixes is at least

```math
 \exp(-nh-O_p(\epsilon n)).
```

Indeed the product over **all** appearances of positive edges has that lower bound by taking logarithms, and omitting the factors inside exceptional blocks can only increase it.

For fixed $`c,L`$ choose $`\epsilon`$ small enough that $`\delta=b^m\epsilon L\lt1/2`$. There are at most $`(j+1)\exp(jH_2(\delta))`$ ways to mark at most $`\delta j`$ blocks, with $`H_2(t)=-t\log t-(1-t)\log(1-t)`$. Including the finitely many initial words gives a covering count whose logarithm divided by $`n`$ has upper limit at most

```math
 h+O_p(\epsilon)+\frac{\log u}{L}
 +\delta\left(\log b-\frac{\log u}{L}\right)
 +\frac{H_2(\delta)}{L}.
```

Every point of the limiting set passes the frequency test eventually. For instance, sum the covers over sufficiently large $`j`$ after raising their diameters to any power greater than this upper rate divided by $`\log b`$. The sum converges. Let $`\epsilon\downarrow0`$ at fixed $`c,L`$. The dimension is at most

```math
 \frac{h}{\log b}+\frac{\log u}{L\log b}
 =\frac{h}{\log b}-v_1c+O(c^{1+\eta}).
```

This proves (11) and finishes the proof of both theorems.
