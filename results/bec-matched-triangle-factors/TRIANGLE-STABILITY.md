# Stability for the Bollobás–Eldridge–Catlin packing conjecture

**Written partial theorem, 14 December 2026.** Direct author checks only. No independent mathematical review or formal verification. The unrestricted conjecture remains open.

Two simple graphs of order $`n`$ **pack** if there is a bijection from the first vertex set to the second taking edges to nonedges. For a graph $`G`$ of maximum degree at most $`d`$, write

~~~math
t_d(x)=\frac{2e(G[N_G(x)])}{d^2},
\qquad
\tau_d(G)=\frac{1}{n}\sum_x t_d(x)=\frac{6\,\#\{\text{triangles in } G\}}{nd^2}.
~~~

**Theorem.** For every $`0<\eta<1`$ there exist $`\rho>0`$ and $`D`$ such that graphs $`H,F`$ of order $`n`$ with integer degree caps $`a,b\ge D`$ pack if

~~~math
ab\le (1+\rho)n,\qquad
\tau_a(H)\le 1-\eta,\qquad \tau_b(F)\le 1-\eta .
~~~

There is no relation required between the caps. In particular the theorem allows a positive proportion of disjoint maximum cliques in **each** graph. The average condition on either graph alone would fail for this product gain. Take $`H`$ to consist of one clique of size $`a+1`$ and isolates, and $`F`$ of $`a`$ cliques of size $`b+1`$, with $`n=a(b+1)`$. The first clique cannot be placed, although $`ab<n`$ and $`\tau_a(H)\to0`$ as both caps grow.

**Consequence for [ProofAtlas 442](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-bollob-s-eldridge-catlin-graph-packing-conjecture).** Consider any sequence of counterexamples of order tending to infinity, even at the inclusive [Bollobás–Eldridge–Catlin](https://doi.org/10.1016/0095-8956(78)90030-8) bound $`(a+1)(b+1)\le n+1`$, with actual maximum degrees. This includes the Atlas formulation $`(a+1)(b+1)<n+1`$. By [Kim and Liu, Theorems 1.3 and 1.4](https://arxiv.org/html/2612.10346v1), both degrees tend to infinity and $`ab/n\to1`$. The theorem above forces

~~~math
\max\{\tau_a(H),\tau_b(F)\}\longrightarrow 1.
~~~

Consequently one can choose a side $`G`$ in each pair, of maximum degree $`d`$, and change $`o(nd)`$ edges to obtain disjoint cliques of orders $`(1+o(1))d`$ and $`o(n)`$ isolated vertices. We give the structural deduction at the end.

## Why alter the fixing probabilities?

We use [Kim and Liu, Sections 9–12](https://arxiv.org/html/2612.10346v1#S9) and the repository's [uniform forbidden board theorem](https://github.com/1337isnot1337/solved-conjectures/blob/0569b08d80f6952a9978ad0f25934d8ddf060f2b/research/bec-list-packing-uniform-board-density.md). The [local sparsity argument](https://github.com/1337isnot1337/solved-conjectures/blob/79c9d004def87716801307e0feefc6b6841eff67/research/bec-locally-sparse-source-no-target-cut.md) counts two fixed neighbors forbidding the same placement. This saves nothing between two clique components, since such a pair of fixed placements would itself conflict. A whole rectangle of positive area can have this problem. See also the [compatible-pair calculation](https://github.com/1337isnot1337/solved-conjectures/blob/869fac471905486af044535fd31b0207cd5aba57/research/bec-compatible-pair-overlap-reserve.md).

We give slightly less weight to pairings of vertices with exceptionally dense neighborhoods in both graphs. Centering both weights preserves all fixing marginals. The change costs little where repeated prohibitions are available. Where repeats can fail, the neighbors themselves have high triangle counts, so the change helps. We will concentrate the indicator of **any** prohibition directly. A separate local lemma argument handles arbitrarily slow growth of the smaller cap.

It suffices to work along sequences with $`\min(a,b)\to\infty`$. If no constant $`D`$ works for our fixed $`\rho`$, counterexamples with both caps tending to infinity exist. We may take $`a\le b`$ by symmetry and assume $`n/2\le ab\le 2n`$, using Kim and Liu's fixed-slack theorem for smaller products (as throughout their large-degree proof, degree upper bounds suffice). In particular $`a+b=o(n)`$.

## 1. A strict saving in every cell in expectation

Choose a uniform bijection $`\pi`$ from the source $`H`$ to the target $`F`$. A conflict is a source edge whose image is a target edge. Write $`Q(y,v)`$ for the conditional probability that $`y`$ meets no conflict given $`\pi(y)=v`$. Kim and Liu's Lemma 9.5 with parameter 2 gives $`Q\ge e^{-3}`$. Take a fixed $`0<\gamma<e^{-3}/4`$. Put

~~~math
f(y)=t_a(y)-\tau_a(H),\qquad g(v)=t_b(v)-\tau_b(F),
\qquad R(y,v)=\gamma-\lambda f(y)g(v)
~~~

for $`0<\lambda\le\gamma/2`$ to be chosen. Both centered functions have absolute value at most one. Independently flag each possible placement with probability $`R(y,v)/Q(y,v)`$, independently of the permutation. Fix $`y`$ if it meets no conflict and its assigned placement is flagged. Let $`Y`$ be the fixed set and $`W=\pi(Y)`$. Each cell is fixed with probability $`R(y,v)/n`$, so every source and target vertex is fixed with probability $`\gamma`$.

For every $`x,u`$, let $`K(x,u)`$ count the $`y\in Y\cap N_H(x)`$ with $`\pi(y)\in N_F(u)`$, and set $`P(x,u)=\mathbf1_{\{K(x,u)>0\}}`$. Use all rows and columns, even fixed ones. With $`r_x=d_H(x)/a`$, $`s_u=d_F(u)/b`$ and

~~~math
p_x=\frac1a\sum_{y\in N_H(x)}f(y),\qquad
q_u=\frac1b\sum_{v\in N_F(u)}g(v),
~~~

we have $`\mathbb E K(x,u)=(ab/n)(\gamma r_xs_u-\lambda p_xq_u)`$.

Fix $`0<\alpha<\eta/20`$. If $`t_a(x)>1-\alpha`$, then $`r_x>1-\alpha`$, and $`N_H(x)`$ misses at most $`\alpha a^2/2`$ unordered edges. For $`y\in N_H(x)`$ let $`m_y`$ count the members of $`N_H(x)`$ outside $`N_H(y)`$, including $`y`$ itself. Then $`\sum_y m_y\le \alpha a^2+a`$. Deleting these $`m_y`$ vertices loses at most $`am_y`$ edges. Thus

~~~math
p_x\ge r_x(\eta-\alpha)-2\alpha-2/a\ge\eta/2
~~~

for large caps. The same holds for $`q_u`$ if $`t_b(u)>1-\alpha`$. When both bounds hold, the saving in the parentheses is at least $`\lambda\eta^2/4`$.

Put $`\beta=\alpha/8`$. If either relative degree is below $`1-\beta`$, the parentheses are at most $`\gamma(1-\beta)+\lambda`$. In the remaining case both degrees are high and at least one local triangle density is at most $`1-\alpha`$. On that side a uniform distinct pair of neighbors is nonadjacent with probability at least $`\alpha/2`$ for large caps, by dividing the ordered edge count by the number of ordered distinct pairs.

Here $`\Pr(K(x,u)\ge2)\ge c>0`$ uniformly, with $`c`$ independent of $`\lambda`$. Indeed the expected number of unordered pairs in $`N_H(x)`$ sent into $`N_F(u)`$ is

~~~math
\binom{d_H(x)}{2}\frac{d_F(u)(d_F(u)-1)}{n(n-1)}=\Omega(1).
~~~

At least an $`\alpha/2`$ fraction in expectation have no mutual conflict. Conditional on each such prescribed pair of assignments, forbid every further hit of the cell and every conflict with either assigned vertex. This amounts to at most three rectangles on the remaining permutation, each with sides at most $`a,b`$. The probability of avoiding them is bounded below by a constant. For clarity, the forbidden single assignments have probability $`1/(n-2)`$, their row and column conflict graph has degree at most $`3(a+b)`$, and there are at most $`3ab`$ events. The [Lu–Székely lopsided local lemma for injections](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63) with charges $`2/(n-2)`$ gives the lower bound $`(1-2/(n-2))^{3ab}`$. Both flags then pass with probability at least $`(\gamma/2)^2`$. Requiring exactly two hits before flagging makes the counted events disjoint.

Since $`P\le K-\mathbf1_{\{K\ge2\}}`$, choose $`\lambda<\min(\gamma\beta/2,c/4,\gamma/2)`$. The three cases give a constant $`0<\kappa<\gamma/8`$ such that

~~~math
\mathbb E P(x,u)\le (ab/n)\gamma-4\kappa
~~~

uniformly. Here we used $`1/2\le ab/n\le2`$. Fix $`\rho>0`$ sufficiently small that $`\gamma\rho<\kappa`$ and $`(1-\gamma)\rho<\kappa/4`$. Henceforth $`ab\le(1+\rho)n`$ and every mean entry is at most $`\gamma-3\kappa`$.

## 2. All rectangles at once

Let $`M=P-\mathbb E P`$ and let $`\|\cdot\|`$ be the Euclidean operator norm. We prove

~~~math
\mathbb E\|M\|^4=O(n^3(a+b))=o(n^4).
~~~

This estimate concerns the thresholded matrix $`P`$. The fourth moment for the multiplicity matrix in Kim and Liu does not immediately imply it. We use their **scalar** Poincaré inequality (Definition 12.3 and Lemma 12.4). Swap two images at rate $`1/n`$ per unordered pair and resample each flag at rate one. Variance is bounded by half the expected rate-weighted sum of squared changes.

For a swap of $`i,j`$ list the old and new placements of both endpoints. Also list the unchanged placement of each other vertex meeting a conflict with either endpoint before or after the swap. For a flag resampling list its placement if assigned, otherwise use the empty list. Let $`L`$ be the length of a list, with repetitions allowed. Each change in $`P`$ lies in the union of the rectangles $`N_H(y)\times N_F(v)`$ for listed $`(y,v)`$. The absolute change per entry is at most one.

For each fixed $`(y,v)`$ we need the following estimate, writing $`m(y,v)`$ for its multiplicity on the list of a jump:

~~~math
\mathbb E\sum_{\text{jumps}}\mathrm{rate}\ L\,m(y,v)=O(1/n).
\tag{1}
~~~

For an endpoint, a specified old or new placement has probability $`1/n`$, and there are at most $`n`$ relevant swaps. Conditional on any prescription of at most three distinct assignments the expected list length for a given swap is bounded. Indeed, also reveal its two endpoint images if necessary. Each endpoint has at most five already exposed possible conflict neighbors and in expectation at most $`ab/(n-5)`$ further ones, before or after the swap. For a nonendpoint $`y`$, condition on $`\pi(y)=v`$. There are at most $`an`$ choices of a neighboring endpoint and its partner. A conflict before or after requires one of their images to lie in $`N_F(v)`$, with probability at most $`2b/(n-1)`$. After exposing both images the same conditional length bound applies. Including the swap rate gives $`O(ab/n)=O(1)`$ conditional on $`\pi(y)=v`$. The flag contribution is at most $`1/n`$ unconditionally. This proves (1).

For rows $`x,z`$, write $`B_{xz}=\sum_u M(x,u)M(z,u)`$. A listed placement can affect this sum only if $`y`$ neighbors $`x`$ or $`z`$, and then on at most $`b`$ columns. Telescoping the two factors and squaring gives a bound of $`4b^2 L`$ times the number of such listed placements. By (1),

~~~math
\mathop{\mathrm{Var}} B_{xz}=O(ab^2).
~~~

To bound the mean matrix, fix a column $`u`$ and a real vector $`w`$. A jump changes $`\sum_x w_x M(x,u)`$ in absolute value by at most the sum of $`\sum_{x\in N_H(y)}|w_x|`$ over listed placements with $`v\in N_F(u)`$. Cauchy–Schwarz first over the list and then over each neighborhood, followed by (1), gives

~~~math
\mathop{\mathrm{Var}}\left(\sum_x w_x M(x,u)\right)
\le C\frac{ab}{n}\sum_y\sum_{x\in N_H(y)}w_x^2
\le C' a\|w\|_2^2.
~~~

Thus $`\mathbb E B=\mathbb E(MM^{\mathsf T})`$ is positive semidefinite with norm $`O(na)`$ and trace at most $`n^2`$. Consequently

~~~math
\mathbb E\|M\|^4
\le\mathbb E\mathop{\mathrm{tr}}(B^2)
=\sum_{x,z}\mathop{\mathrm{Var}} B_{xz}
  +\mathop{\mathrm{tr}}\big((\mathbb E B)^2\big)
=O(n^2 ab^2+n^3 a).
~~~

This proves the estimate. In particular the maximum absolute rectangle sum of $`M`$, divided by $`n^2`$, tends to zero in mean, since it is at most $`\|M\|/n`$.

## 3. Local estimates for one side

Here are details of the concentration used below. In either orientation let $`A`$ denote the cap of the side under consideration and $`B'`$ the opposite cap. For a fixed vertex $`x`$ we need two tests, with errors at most $`\zeta A`$ and $`\zeta n`$ respectively for any fixed $`\zeta>0`$:

1. the number of fixed neighbors of $`x`$ differs from its mean by at most the first error,
2. the size of the union of opposite neighborhoods of the images of these fixed neighbors differs from its mean by at most the second error.

The second statistic is exactly the full row sum of $`P`$ in this orientation. We also need the fixed count in an arbitrary **deterministic** set of vertices, to error $`\zeta n`$. For the two local tests, the failure probabilities are $`O_{\zeta,k}(A^{-k})`$ for every fixed $`k`$, even conditional on any single specified assignment, with the **unconditional** means. More precisely for $`D_*= \lceil\log^2 A\rceil`$ they are bounded by

~~~math
C\exp(-c_\zeta A/D_*^2)+C A^2\exp(-cD_*\log D_*).
\tag{2}
~~~

The same bound holds with any larger truncation level $`D_*`$ by the proof below, with a vacuous first term if the fluctuation scale exceeds the requested error. For the deterministic set replace $`A`$ throughout (2) by $`n`$, without conditioning. In this last test the first exponential alone, with $`D_*=\lceil\log^2 n\rceil`$, bounds the deviations of a truncated statistic, which agrees with the desired count for **every** set on the same event of probability $`1-o(1)`$.

To see this, represent the assigned flags by independent uniform marks on vertices of the tested side, passed at the threshold for the assigned cell. This gives the same law conditional on the permutation, also in the inverse orientation. Let $`S`$ be the tested neighborhood or deterministic set, $`m=A`$ or $`n`$ respectively. A single placement contributes a singleton for counts (its own label), or a set of size at most $`B'`$ for the union. Write $`l=1`$ or $`B'`$ accordingly.

First take the union for all passing marks in $`S`$, ignoring conflicts. Conditional on the marks its size concentrates by exposing the at most $`m`$ assignments, since one exchange changes the size by at most $`2l`$. From that size subtract the loss from deleting passing vertices meeting conflicts. Truncate the loss by maximizing it over subsets of the deletions for which one conflict neighbor per deletion can be exhibited, with no vertex witnessing more than $`D_*=\lceil\log^2 m\rceil`$ deletions. The truncated loss agrees with the full loss unless some vertex has more than $`D_*`$ conflicts into $`S`$.

For this exception it suffices to consider the at most $`m A`$ potential conflict edges starting in $`S`$. Expose both images of any one edge. For the outside witness endpoint (which may itself belong to $`S`$), further conflict neighbors are counted by sampling without replacement, with at most $`A`$ draws and at most $`B'`$ successes in the population, apart from a constant number of prescribed assignments. The mean is bounded since $`AB'\le2n`$. The factorial moment bound gives the second term of (2), also under one prescribed assignment. For deterministic sets use the common event that **all** conflict degrees are at most $`\lceil\log^2 n\rceil`$, by the same bound.

For fixed marks a maximizing certificate uses the positions in $`S`$ and the witnesses, at most $`2m`$ positions. Changing $`j`$ certificate positions can reduce the truncated loss by at most $`C l(D_*+1)j`$. Discard the deletions with a changed endpoint or witness, at most $`(D_*+1)j`$, and account also for at most $`j`$ changed contributions in each of the two unions defining the loss. The surviving certificate remains feasible. [Talagrand's permutation convex distance inequality, Section 5](https://arxiv.org/abs/math/9406212) therefore gives deviations $`t`$ about a median with tails $`C\exp(-ct^2/(ml^2(D_*+1)^2))`$. Indeed the normalized indicator of the certificate separates the high point from the lower level set by distance at least $`t/(Cl(D_*+1)\sqrt{2m})`$. Use the median lower set for the upper tail and the lower tail set against points at or above the median for the other tail. Integration allows centering at the mean with adjusted constants.

Changing one mark alters either conditional mean over permutations by at most $`2l`$, by dropping that deletion if needed. Bounded differences over the marks finishes the estimates since $`AB'\le2n`$. The difference of means caused by truncation is negligible by the exception bound. All arguments apply with one assignment prescribed by working on the remaining permutation. To compare the two centers, force this assignment by exchanging its source with the current preimage of its target. The resulting permutation is uniform under the prescription. The expected number of changed contributors is bounded, by conditioning on the two endpoints and their images as in (1), with common marks. Thus the centers differ by $`O(l)`$. This proves (2).

## 4. Simultaneous estimates after removing fixed vertices

Put $`X=V(H)\setminus Y`$, $`U=V(F)\setminus W`$, $`h=|X|=|U|`$. We show that, for any sufficiently small fixed $`\zeta>0`$, there is an outcome with

~~~math
\begin{aligned}
|h-(1-\gamma)n|&\le\zeta n,
\\ \Delta(H[X])&\le (1-\gamma+\zeta)a,\qquad
\Delta(F[U])\le (1-\gamma+\zeta)b,
\\ \max_x\sum_{u\in U}P(x,u),\quad
\max_u\sum_{x\in X}P(x,u)
&\le \big((1-\gamma)(\gamma-3\kappa)+3\zeta\big)n,
\end{aligned}
~~~

and with maximum absolute rectangle sum of $`M`$ equal to $`o(n^2)`$. The maxima can include fixed endpoints. The degree estimates follow from test 1 and the fixing marginals, since for instance every residual source degree is at most $`(1-\gamma)d_H(x)+\zeta a`$.

### Both caps at least the tenth power of the logarithm

If $`a\ge\log^{10} n`$, use (2) with the enlarged $`D_*=\lceil\log^2 n\rceil`$ for **both** sides. The first exponent is at least of order $`\log^6 n`$, and the second absorbs even a polynomial in $`n`$. This choice makes the bound summable over all local tests. Every row support of $`P`$ is a union of at most $`a`$ target neighborhoods. Every column support is a union of at most $`b`$ source neighborhoods. There are at most $`2(n+1)^{a+b}`$ such deterministic tests for fixed counts. Apply the truncated global estimate of Section 3 to all these sets and the full vertex sets. Its first exponential is summable over the tests because $`(a+b)\log(n+1)=O(n/\log^9 n)`$. The common exception for the truncation costs $`o(1)`$ only once. Thus restricting a row to $`U`$ or a column to $`X`$ multiplies its full size by $`1-\gamma`$ up to $`\zeta n`$. Apply test 2 and the mean bound of Section 1. Section 2 and Markov's inequality give the rectangle estimate simultaneously.

### A slowly growing smaller cap

Suppose $`a<\log^{10} n`$. We will impose all source tests by the local lemma and all other conditions by comparing probabilities. This avoids a union bound over $`n`$ events with tails depending only on $`a`$.

For each source $`x`$, let $`E_x`$ be failure of either local test in Section 3. It depends on the assignment of the radius-two ball $`S_x`$ in $`H`$ and the assigned flags of its neighbors. Both unconditionally and given any one assignment, $`\Pr(E_x)\le a^{-14}`$ for large $`a`$, by (2). Split $`E_x`$ into disjoint atoms prescribing the assignment of $`S_x`$ and the assigned neighbor flags. Join atoms when their prescribed domains or ranges intersect. This is a negative dependency graph. Indeed one may force the prescribed injection of an atom by successive swaps into its target positions, obtaining the uniform permutation conditional on that injection. Any realized nonneighbor is preserved since its domain and range are disjoint from those prescribed. Setting the required independent flags also preserves all such realizations. Hence the probability of avoiding any family of nonneighbors conditional on the atom is at most its unconditional value, which gives the lopsided inequality by Bayes' rule.

The total probability mass of atoms using a given source position is at most $`(1+a^2)a^{-14}`$. For a given target $`v`$ the bound is the same, since

~~~math
\sum_x\sum_{y\in S_x}\Pr(E_x,\pi(y)=v)
\le\sum_x |S_x|a^{-14}/n .
~~~

Each atom therefore sees $`O(a^{-10})`$ probability mass. Charges twice the atom probabilities satisfy the local lemma for large $`a`$. Since the total mass is at most $`na^{-14}`$, the probability all source tests pass is at least $`\exp(-4na^{-14})`$.

We now list events whose combined failure probability is smaller than this lower bound. For events involving the whole outcome we may use one independent mark per source as in Section 3. A swap changes at most $`2+2a`$ source fixing decisions, and a mark change affects at most one. For a statistic changing by at most $`L_0`$ per such operation, exposure of the permutation followed by the marks gives tails $`2\exp(-c t^2/(nL_0^2))`$ at deviation $`t`$. Two possible images at a reveal are coupled by a single swap.

- Fixed counts on either side in deterministic sets have $`L_0=O(a)`$. Use error $`\zeta n`$ for the full sets and for all unions of at most $`a`$ target neighborhoods. This handles the size and row restrictions, with at most $`2+(n+1)^a`$ tests. For target neighborhoods themselves use error $`\zeta b`$ for the degree estimate. Since $`b\ge n/(2a)`$, the weakest exponent is of order $`n/a^4`$.
- The maximum absolute rectangle sum divided by $`n^2`$ has $`L_0=O(a/n)`$ because the changed cells lie in $`O(a)`$ rectangles of size at most $`ab`$. Its mean tends to zero by Section 2. Take deviation $`1/a`$, with exponent of order $`n/a^4`$.
- The restricted column sum $`C_u=\sum_{x\notin Y}P(x,u)`$ has $`L_0=O(a^2)`$. Each changed contributor affects at most $`a`$ rows in this column, and at most $`2+2a`$ row masks change. Use deviation $`\zeta n`$ for each of the $`n`$ columns, again with exponent of order $`n/a^4`$.

For the last test we must justify the center. Uniformly in $`x,u`$ we claim

~~~math
\mathbb E[\mathbf1_{\{x\notin Y\}}P(x,u)]
=(1-\gamma)\mathbb E P(x,u)+o(1).
\tag{3}
~~~

In computing $`P(x,u)`$ only, ignore conflicts with $`x`$ when deciding whether to use its neighbors. Denote the resulting entry by $`P^-(x,u)`$. It differs only if some neighbor $`y`$ maps into $`N_F(u)`$ and $`\pi(x)`$ neighbors $`\pi(y)`$. This has probability at most $`ab^2/(n(n-1))=O(1/a)`$. Reveal the assignments in $`S_x\setminus\{x\}`$ and the marks of the neighbors, determining $`P^-`$. The conditional probability that $`x`$ is fixed differs by $`O(a^2/n)`$ from

~~~math
Z_x=\frac1n\sum_v \frac{R(x,v)}{Q(x,v)}
\,\mathbf1_{\{N_F(v)\cap\pi(N_H(x))=\varnothing\}},
~~~

since only $`O(a^2)`$ of the possible images are already occupied. In particular $`\mathbb E Z_x=\gamma+O(a^2/n)`$. Exposing the at most $`a`$ neighbor images changes this average by at most $`2b/n`$ per transposition, so its mean absolute deviation is $`O(\sqrt a\,b/n)=o(1)`$. Multiply the conditional probability by the revealed indicator $`P^-`$, take expectations and restore $`P`$. This gives (3) and the required column estimate.

The logarithm of the number of global tests is $`O(a\log n)=o(n/a^4)`$. Their combined failure probability is at most $`\exp(-c_\zeta n/a^4)`$ after reducing the constant. This is smaller than $`\exp(-4na^{-14})`$ for all sufficiently large $`a`$. Intersecting with success of the source tests proves the simultaneous assertion.

## 5. Complete the packing

On $`X\times U`$ forbid the cells of $`P`$. These are exactly the placements that conflict with the fixed part. Write $`s=\gamma-2\kappa`$ and $`\varepsilon=\gamma-\kappa`$. For sufficiently small fixed $`\zeta`$, Section 4 gives maximum forbidden degree at most $`sh`$, while Sections 1 and 2 give at most $`s|S||T|+o(h^2)`$ forbidden cells in every rectangle $`S\times T`$. Rounding up the residual degree bounds, their product divided by $`h`$ is at most

~~~math
\frac{(1-\gamma+\zeta)^2(1+\rho)}{1-\gamma-\zeta}+o(1)
\le 1-\varepsilon .
~~~

Indeed at $`\zeta=0`$ the main term is at most $`1-\gamma+\kappa/4`$. Both rounded caps tend to infinity and $`s<\varepsilon`$. The [uniform forbidden board theorem](https://github.com/1337isnot1337/solved-conjectures/blob/0569b08d80f6952a9978ad0f25934d8ddf060f2b/research/bec-list-packing-uniform-board-density.md) now applies with order $`h`$. Its packing of the residual graphs avoids every conflict with the fixed placements, which are themselves compatible. This proves the theorem.

**One-sided variant.** If on one side **every** local triangle density is at most $`1-\eta`$, the same product gain holds against an arbitrary other graph. Set $`\lambda=0`$. In Section 1 the case of two nearly complete neighborhoods never occurs. The low-degree and compatible-pair estimates give the same strict mean saving, and Sections 2–5 are unchanged. This also removes the polylogarithmic lower bound on the smaller cap in the [local product gain](https://github.com/1337isnot1337/solved-conjectures/blob/d03f331fac2abece6942548c8f91127e86993025/research/bec-locally-sparse-supercritical-lists.md) when no extra placement restrictions are imposed.

## 6. From triangle density to a union of cliques

Suppose $`\tau_d(G)\to1`$. Choose $`\delta=o(1)`$ positive so that all but $`o(n)`$ vertices have $`t_d(x)\ge1-\delta`$, for example $`\delta=\sqrt{1-\tau_d(G)}`$. Call these vertices good. A good closed neighborhood has size between $`(1-\delta)d`$ and $`d+1`$, misses at most $`\delta d^2/2`$ pairs, and sends at most $`\delta d^2`$ edges outside itself. For the last bound sum the degrees of the neighbors and subtract twice the edges among them.

Start with an empty union. Repeatedly add a good closed neighborhood centered outside the union that meets it in at most $`\sqrt\delta\,d`$ vertices. Retain its newly added vertices as a block. Each block has order $`(1+o(1))d`$, so there are $`O(n/d)`$ additions. The final union has boundary $`O(\delta nd)`$ by summing the original boundaries. Every remaining good vertex has more than $`\sqrt\delta\,d`$ neighbors inside it, leaving only $`O(\sqrt\delta\,n)`$ such vertices.

Fill the missing pairs within the blocks. Every edge between blocks leaves the original closed neighborhood that produced the earlier block, since all its vertices had entered the union by that time. These two edit costs are $`O(\delta nd)`$ in total. Isolating the $`o(n)`$ remaining vertices costs $`o(nd)`$ more. This proves the structural consequence.

There is also a version inside the original graph. Within each block remove the vertices missing more than $`\delta^{1/4}d`$ of the other vertices. There are at most $`\delta^{3/4}d`$ such vertices per block by the missing-pair bound. The remaining blocks cover all but $`o(n)`$ vertices. Each has minimum internal degree $`(1-o(1))d`$ and every retained vertex has $`o(d)`$ neighbors outside its block, including the exceptional vertices in that count.

The edit estimate gives no license to undo the edits in a packing. A single restored edge can collide with the other graph. Handling this near-clique regime at the exact degree product, and excluding finite counterexamples, remain necessary for a full proof.
